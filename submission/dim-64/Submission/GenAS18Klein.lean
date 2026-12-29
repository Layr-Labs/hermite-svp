import Submission.GenAS18Sampler
import Submission.GenAS18ProjNorm

/-!
# Certified RV64IM `as18_klein_sample` (`2145..2284`)

Formally certifies the RV64IM Klein back-substitution discrete Gaussian sampler
`as18_klein_sample` (`2145..2284`) via `RandSpec`, proving exact distributional
equivalence to the pure `ProbComp (Fin m → Int)` model `rv64KleinSample`:

- For `u = m - 1` down to `0`:
  1. Computes `ctr = - ∑_{v=u+1}^{m-1} cur[v] * MU[pos+v][pos+u]` (Q384, 14 words)
     in `CENTER` via `kl_v_loop` (`2162..2227`).
  2. Splits `c0 = center[6]` (signed 64-bit) and `f = center[5]` (unsigned 64-bit)
     into `expBuf[30..31]`, satisfying `ctr = 2^384 * c0.toInt + 2^320 * f + r` with `0 ≤ r < 2^320`.
  3. Computes `pi_over_sig2 = (D[pos+u] * pi_over_s2) / 2^384` (Q192, 4 words)
     into `expBuf[32..35]`.
  4. Calls `run_as18_sample_1d` (`B = 15`, `R = 3500`) and stores `cur[u] = z` in `cur_vec[u]`.
- Proves all-paths cycle bound `cyKlein m` and memory framing `KlMod al`, preserving
  all lattice/GSO memory (`B`, `D`, `MU`) and `FPRegs`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP HermiteSVP.AS18
open scoped BigOperators

-- =====================================================================
-- 1. Pure `ProbComp` Model & Cycle / Frame Definitions
-- =====================================================================

/-- Fixed-point Klein parameters hardcoded in `as18_klein_sample` (`2271..2273`). -/
def AS18_KLEIN_B : Nat := 17
def AS18_KLEIN_R : Nat := 2097153

/-- Exact Q384 integer center computed by `kl_v_loop` for coordinate `u`. -/
def kleinCenterInt (MU : Nat → Nat → Int) (pos m u : Nat) (cur : Fin m → Int) : Int :=
  - ∑ w : Fin m, if u < w.val then cur w * MU (pos + w.val) (pos + u) else 0

/-- Exact 1D threshold parameter `pi_over_sig2` computed by `as18_klein_sample` for coordinate `u`. -/
def kleinPiOverSig2 (D : Nat → Int) (pi_over_s2 pos u : Nat) : Nat :=
  ((D (pos + u)).toNat * pi_over_s2 / 2 ^ FP_P) % 2 ^ 256

/-- Exact `c0` and `f` extracted from Q384 signed center `ctr`. -/
def kleinC0 (ctr : Int) : Int := ctr / (2 : Int) ^ FP_P
def kleinF (ctr : Int) : Nat := ((ctr % (2 : Int) ^ FP_P) / (2 : Int) ^ 320).toNat

/-- Pure `ProbComp` model of the `kl_u_lp` loop (`rem = u + 1` down to `0`). -/
def rv64KleinLoop (D : Nat → Int) (MU : Nat → Nat → Int) (pi_over_s2 pos m : Nat) :
    Nat → (Fin m → Int) → ProbComp (Fin m → Int)
  | 0, cur => pure cur
  | rem + 1, cur => do
      let ctr := kleinCenterInt MU pos m rem cur
      let c0 := kleinC0 ctr
      let f := kleinF ctr
      let pi_sig2 := kleinPiOverSig2 D pi_over_s2 pos rem
      let z ← rv64Sample1D AS18_KLEIN_B AS18_KLEIN_R c0 (2 ^ (AS18_KLEIN_B - 1))
        (s1dThresh AS18_KLEIN_B f pi_sig2)
      let cur' : Fin m → Int := fun w => if w.val = rem then z else cur w
      rv64KleinLoop D MU pi_over_s2 pos m rem cur'

/-- Pure `ProbComp` model of `as18_klein_sample`. -/
def rv64KleinSample (D : Nat → Int) (MU : Nat → Nat → Int) (pi_over_s2 pos m : Nat) :
    ProbComp (Fin m → Int) :=
  rv64KleinLoop D MU pi_over_s2 pos m m (fun _ => 0)

/-- Memory predicate for `kl_v_loop` (`2162..2227`): `V`, `CENTER`, `TMP1`. -/
def KlVMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  a = al.as18Base + OFF_AS18_V ∨
  InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W) ∨
  InRange a al.tmp1Addr (al.tmp1Addr + 8 * FP_L_W)

/-- Memory predicate for `as18_klein_sample` (`2145..2284`):
`RA_SUB`, `U`, `V`, `CUR_VEC[0..43]`, `expBuf[0..61]`, `CENTER`, `TMP1`, `TMP2`, `sb[0..31]`. -/
def KlMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  a = al.as18Base + OFF_AS18_RA_SUB ∨
  a = al.as18Base + OFF_AS18_U ∨
  a = al.as18Base + OFF_AS18_V ∨
  InRange a (al.curVecAddr 0) (al.curVecAddr AS18_BETA) ∨
  InRange a (al.expBufAddr 0) (al.expBufAddr 62) ∨
  InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W) ∨
  InRange a al.tmp1Addr (al.tmp1Addr + 8 * FP_L_W) ∨
  InRange a al.tmp2Addr (al.tmp2Addr + 8 * (2 * FP_L_W)) ∨
  (InRange a al.bl.lay.sb (al.bl.lay.sb + 256) ∧ a ≠ al.bl.lay.sb + 104 ∧ a ≠ al.bl.lay.sb + 120)

/-- Per-coordinate cycle budget for `kl_u_lp` (upper bound). -/
def cyKleinStep (m : Nat) : Nat :=
  6000 + m * 800 + cyS1d AS18_KLEIN_R

/-- Total cycle budget for `as18_klein_sample` (`2145..2284`). -/
def cyKlein (m : Nat) : Nat :=
  50 + m * cyKleinStep m

-- =====================================================================
-- 2. Arithmetic & Address Helpers
-- =====================================================================

private theorem two_pow_add_nat_kl {a b c : Nat} (h : a + b = c) :
    (2 : Nat) ^ a * 2 ^ b = 2 ^ c := by rw [← pow_add, h]

private theorem two_pow_add_int_kl {a b c : Nat} (h : a + b = c) :
    (2 : Int) ^ a * (2 : Int) ^ b = (2 : Int) ^ c := by rw [← pow_add, h]

private theorem getS_add_of_nat_mod_kl {s s' : State} {dst pa pb M : Nat} (hM : 0 < M)
    (hmod : getU s' dst M = (getU s pa M + getU s pb M) % 2 ^ (64 * M))
    (hlo : -(2 ^ (64 * M - 1) : Int) ≤ getS s pa M + getS s pb M)
    (hhi : getS s pa M + getS s pb M < 2 ^ (64 * M - 1)) :
    getS s' dst M = getS s pa M + getS s pb M := by
  have hint : ((getU s' dst M : Int) - ((getU s pa M : Int) + (getU s pb M : Int))) % (2 ^ (64 * M) : Int) = 0 := by
    rw [hmod]
    have hdiv := Nat.div_add_mod (getU s pa M + getU s pb M) (2 ^ (64 * M))
    set q := (getU s pa M + getU s pb M) / 2 ^ (64 * M)
    set r := (getU s pa M + getU s pb M) % 2 ^ (64 * M)
    have h1 : (r : Int) - ((getU s pa M : Int) + (getU s pb M : Int)) = (2 ^ (64 * M) : Int) * (-(q : Int)) := by
      have hcast : ((2 ^ (64 * M) : Nat) : Int) * (q : Int) + (r : Int) = (getU s pa M : Int) + (getU s pb M : Int) := by
        exact_mod_cast hdiv
      push_cast at hcast; linarith
    rw [h1]; exact Int.mul_emod_right _ _
  exact getS_add_of_mod hM hint hlo hhi

private theorem two_pow_pos_int_kl (a : Nat) : (0 : Int) < (2 : Int) ^ a := by positivity

private theorem kl_sb_le_base {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) : al.bl.lay.sb + 256 ≤ al.as18Base := by
  simp only [AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, FPLayout.sbEnd,
    FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
    FPLayout.bBase, FPLayout.tb]
  omega

private theorem kl_dAddr_end_le_sbEnd {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {i : Nat} (hi : i < k) :
    lay.dAddr i + 8 * FP_L_W ≤ lay.sbEnd := by
  simp only [FPLayout.dAddr, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase]
  have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) :=
    Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at h1; omega

private theorem kl_muAddr_end_le_sbEnd {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a b : Nat} (ha : a < k) (hb : b < a) :
    lay.muAddr a b + 8 * FP_L_MU ≤ lay.sbEnd := by
  have hlt := lay.muTriIdx_lt ha hb
  simp only [FPLayout.muAddr, FPLayout.sbEnd]
  have : (lay.muTriIdx a b + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
  rw [Nat.add_mul, one_mul] at this; omega

private theorem bv64_toInt_ofInt_kl {x : Int} (hlo : -((2 : Int) ^ 63) ≤ x) (hhi : x < (2 : Int) ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  rw [show ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 by push_cast]
  by_cases hx : 0 ≤ x
  · rw [Int.emod_eq_of_lt hx (by omega)]
    have hlt : x < ((2 : Int) ^ 64 + 1) / 2 := by omega
    rw [if_pos hlt]
  · have hmod : x % (2 : Int) ^ 64 = x + (2 : Int) ^ 64 := by
      have h1 : x = (x + (2 : Int) ^ 64) + (-1) * (2 : Int) ^ 64 := by ring
      conv_lhs => rw [h1]
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]
    have hnot : ¬ (x + (2 : Int) ^ 64 < ((2 : Int) ^ 64 + 1) / 2) := by omega
    rw [if_neg hnot]; omega

private theorem bv64_toInt_ofNat {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  have h1 : BitVec.ofNat 64 n = BitVec.ofInt 64 (n : Int) := (BitVec.ofInt_natCast 64 n).symm
  rw [h1]
  exact bv64_toInt_ofInt_kl (by omega) (by omega)

private theorem step_add_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg} (hidx : idx + 1 < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADD rd rs1 rs2)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 + s.getReg rs2 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 + s.getReg rs2) (by omega) hpc hdec rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩ rfl hrd

private theorem step_sub_bv_kl {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg} (hidx : idx + 1 < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 - s.getReg rs2 ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 - s.getReg rs2) (by omega) hpc hdec rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩ rfl hrd

private theorem step_addi_imm_kl {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {imm : BitVec 12} (hidx : idx + 1 < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 + signExtend12 imm ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 + signExtend12 imm) (by omega) hpc hdec rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩ rfl hrd

private theorem step_blt_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13} (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 off)))
    (hbr : execInstrBr s (.BLT rs1 rs2 off) = s.setPC (BitVec.ofNat 64 (4096 + 4 * target))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl hbr

private theorem step_slli_nat_ex {regions : MemoryRegions} {s : State} {idx a sh : Nat}
    {rd rs1 : Reg} (hidx : idx + 1 < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 (BitVec.ofNat 6 sh))))
    (h1 : s.getReg rs1 = BitVec.ofNat 64 a)
    (hsh : sh < 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a * 2 ^ sh) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hval : s.getReg rs1 <<< (BitVec.ofNat 6 sh).toNat = BitVec.ofNat 64 (a * 2 ^ sh) := by
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsh]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hmul : (a % 2 ^ 64) * 2 ^ sh % 2 ^ 64 = a * 2 ^ sh % 2 ^ 64 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact hmul
  exact step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (a * 2 ^ sh)) (by omega) hpc hdec rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hval]) hrd

private theorem step_srli_nat_ex {regions : MemoryRegions} {s : State} {idx a sh : Nat}
    {rd rs1 : Reg} (hidx : idx + 1 < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs1 (BitVec.ofNat 6 sh))))
    (h1 : s.getReg rs1 = BitVec.ofNat 64 a) (ha : a < 2 ^ 64)
    (hsh : sh < 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a / 2 ^ sh) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hval : s.getReg rs1 >>> (BitVec.ofNat 6 sh).toNat = BitVec.ofNat 64 (a / 2 ^ sh) := by
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsh]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]
  exact step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (a / 2 ^ sh)) (by omega) hpc hdec rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rw [hval]) hrd

/-- Helper: `LUI rd, 1; ADDI rd, rd, imm; ADD rd, x28, rd` sets `rd = as18Base + imm` for `2048 ≤ imm < 4096`. -/
private theorem step_lui1_addi_add_kl {regions : MemoryRegions} {s : State}
    {idx imm base : Nat} {rd : Reg}
    (hidx : idx + 3 < 2 ^ 40) (himm_lo : 2048 ≤ imm) (himm_hi : imm < 4096)
    (hrd : rd ≠ .x0) (hrd28 : rd ≠ .x28)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 base)
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LUI rd (1 : BitVec 20))))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI rd rd (BitVec.ofNat 12 imm))))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD rd .x28 rd))) :
    ∃ sf : State, GuardedRunsLe regions s sf 3 3 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 3)) ∧
      sf.mem = s.mem ∧
      sf.getReg rd = BitVec.ofNat 64 (base + imm) ∧
      (∀ r, r ≠ rd → sf.getReg r = s.getReg r) :=
  step_lui1_addi_add_ex hidx himm_lo himm_hi hrd hrd28 hpc hx28 hdec0 hdec1 hdec2

/-- Splitting a 14-word Q384 signed integer `ctr` (with `|ctr| < 2^446`) at words `6` and `5`:
- `rdW s (ptr + 48) = BitVec.ofInt 64 (kleinC0 ctr)`
- `rdW s (ptr + 40) = BitVec.ofNat 64 (kleinF ctr)`
- `kleinF ctr < 2^64` and `|kleinC0 ctr| ≤ 2^62`. -/
private theorem getS_split_w6_w5 {s : State} {ptr : Nat} {ctr : Int}
    (hget : getS s ptr 14 = ctr)
    (habs : |ctr| < (2 : Int) ^ 446) :
    rdW s (ptr + 48) = BitVec.ofInt 64 (kleinC0 ctr) ∧
    rdW s (ptr + 40) = BitVec.ofNat 64 (kleinF ctr) ∧
    kleinF ctr < 2 ^ 64 ∧
    |kleinC0 ctr| ≤ (2 : Int) ^ 62 := by
  have hdiv6 := getS_floor_div_pow2_eq (s := s) (ptr := ptr) (P_words := 6) (M := 14) (by decide)
  rw [show 64 * 6 = FP_P from rfl, show 8 * 6 = 48 from rfl, show 14 - 6 = 8 from rfl, hget] at hdiv6
  have hc0_abs : |kleinC0 ctr| ≤ (2 : Int) ^ 62 := by
    unfold kleinC0
    have h446 : (2 : Int) ^ 62 * (2 : Int) ^ FP_P = (2 : Int) ^ 446 :=
      two_pow_add_int_kl (by unfold FP_P; decide)
    rw [abs_lt] at habs
    rw [abs_le]
    constructor
    · exact (Int.le_ediv_iff_mul_le (two_pow_pos_int_kl FP_P)).mpr (by linarith)
    · exact ((Int.ediv_lt_iff_lt_mul (two_pow_pos_int_kl FP_P)).mpr (by linarith)).le
  have hlo63 : -((2 : Int) ^ (64 * 1 - 1)) ≤ getS s (ptr + 48) 8 := by
    rw [hdiv6, show (64 * 1 - 1 : Nat) = 63 from rfl]
    have h1 := (abs_le.mp hc0_abs).1
    have h2 : (2 : Int) ^ 62 < (2 : Int) ^ 63 := by decide
    change -((2 : Int) ^ 63) ≤ kleinC0 ctr; omega
  have hhi63 : getS s (ptr + 48) 8 < (2 : Int) ^ (64 * 1 - 1) := by
    rw [hdiv6, show (64 * 1 - 1 : Nat) = 63 from rfl]
    have h1 := (abs_le.mp hc0_abs).2
    have h2 : (2 : Int) ^ 62 < (2 : Int) ^ 63 := by decide
    change kleinC0 ctr < (2 : Int) ^ 63; omega
  have hw6_s : getS s (ptr + 48) 1 = kleinC0 ctr := by
    have htr := getS_trunc_eq (s := s) (dst := ptr + 48) (src := ptr + 48) (Ls := 8) (Ld := 1)
      (by decide) (by decide) (fun _ _ => rfl) hlo63 hhi63
    rw [htr, hdiv6]; rfl
  have hw6 : rdW s (ptr + 48) = BitVec.ofInt 64 (kleinC0 ctr) := by
    have h1 : getS s (ptr + 48) 1 = (rdW s (ptr + 48)).toInt := by
      unfold getS getU
      simp only [Finset.sum_range_one, Nat.mul_zero, Nat.add_zero, pow_zero, Nat.mul_one,
        show 64 * 1 = 64 from rfl]
      rw [BitVec.toInt_eq_toNat_cond]
      split_ifs <;> omega
    rw [← hw6_s, h1, BitVec.ofInt_toInt]
  -- Now word 5: use getS_floor_div_pow2_eq (P_words := 5) (M := 14)
  have hdiv5 := getS_floor_div_pow2_eq (s := s) (ptr := ptr) (P_words := 5) (M := 14) (by decide)
  rw [show 64 * 5 = 320 from rfl, show 8 * 5 = 40 from rfl, show 14 - 5 = 9 from rfl, hget] at hdiv5
  have hmod5 : (getS s (ptr + 40) 9 - (getU s (ptr + 40) 9 : Int)) % ((2 : Int) ^ (64 * 9)) = 0 :=
    getS_sub_getU_mod s (ptr + 40) 9
  have hmod64 : (ctr / (2 : Int) ^ 320) % (2 : Int) ^ 64 = ((rdW s (ptr + 40)).toNat : Int) := by
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod5
    have hpow : (2 : Int) ^ (64 * 9) = (2 : Int) ^ 64 * (2 : Int) ^ (64 * 8) :=
      (two_pow_add_int_kl (by decide)).symm
    have hsplit : getU s (ptr + 40) 9 = (rdW s (ptr + 40)).toNat + 2 ^ 64 * getU s (ptr + 48) 8 := by
      have hs := getU_split s (ptr + 40) 1 8
      rw [show 1 + 8 = 9 from rfl, show 64 * 1 = 64 from rfl, show ptr + 40 + 8 * 1 = ptr + 48 from by omega] at hs
      have h1 : getU s (ptr + 40) 1 = (rdW s (ptr + 40)).toNat := by
        unfold getU; simp only [Finset.sum_range_one, Nat.mul_zero, Nat.add_zero, pow_zero, Nat.mul_one]
      rw [hs, h1]
    have hsplit_i : (getU s (ptr + 40) 9 : Int) = ((rdW s (ptr + 40)).toNat : Int) + (2 : Int) ^ 64 * (getU s (ptr + 48) 8 : Int) := by
      have h264 : ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 := by decide
      rw [hsplit, Int.natCast_add, Int.natCast_mul, h264]
    have hEq : ctr / (2 : Int) ^ 320 =
        ((rdW s (ptr + 40)).toNat : Int) + (2 : Int) ^ 64 * ((2 : Int) ^ (64 * 8) * q + (getU s (ptr + 48) 8 : Int)) := by
      have h1 : getS s (ptr + 40) 9 = (getS s (ptr + 40) 9 - (getU s (ptr + 40) 9 : Int)) + (getU s (ptr + 40) 9 : Int) := by ring
      calc ctr / (2 : Int) ^ 320 = getS s (ptr + 40) 9 := hdiv5.symm
        _ = (getS s (ptr + 40) 9 - (getU s (ptr + 40) 9 : Int)) + (getU s (ptr + 40) 9 : Int) := h1
        _ = (2 : Int) ^ (64 * 9) * q + (getU s (ptr + 40) 9 : Int) := by rw [hq]
        _ = ((2 : Int) ^ 64 * (2 : Int) ^ (64 * 8)) * q + (((rdW s (ptr + 40)).toNat : Int) + (2 : Int) ^ 64 * (getU s (ptr + 48) 8 : Int)) := by rw [hpow, hsplit_i]
        _ = ((rdW s (ptr + 40)).toNat : Int) + (2 : Int) ^ 64 * ((2 : Int) ^ (64 * 8) * q + (getU s (ptr + 48) 8 : Int)) :=
            (fun A B (u v q : Int) => by ring) ((2 : Int) ^ 64) ((2 : Int) ^ (64 * 8))
              ((rdW s (ptr + 40)).toNat : Int) ((getU s (ptr + 48) 8 : Int)) q
    rw [hEq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _)
      (by have hlt := (rdW s (ptr + 40)).isLt
          have h264 : ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 := by decide
          rw [← h264]; exact_mod_cast hlt)]
  have hrem_nn : 0 ≤ ctr % (2 : Int) ^ FP_P := Int.emod_nonneg ctr (two_pow_pos_int_kl FP_P).ne'
  have hrem_lt : ctr % (2 : Int) ^ FP_P < (2 : Int) ^ FP_P := Int.emod_lt_of_pos ctr (two_pow_pos_int_kl FP_P)
  have hf_lt_int : (ctr % (2 : Int) ^ FP_P) / (2 : Int) ^ 320 < (2 : Int) ^ 64 := by
    have h384 : (2 : Int) ^ 64 * (2 : Int) ^ 320 = (2 : Int) ^ FP_P :=
      two_pow_add_int_kl (by unfold FP_P; decide)
    exact (Int.ediv_lt_iff_lt_mul (two_pow_pos_int_kl 320)).mpr (by linarith)
  have hf_nn : 0 ≤ (ctr % (2 : Int) ^ FP_P) / (2 : Int) ^ 320 :=
    Int.ediv_nonneg hrem_nn (two_pow_pos_int_kl 320).le
  have hf_lt : kleinF ctr < 2 ^ 64 := by
    unfold kleinF; omega
  have hdiv320 : ctr / (2 : Int) ^ 320 = (2 : Int) ^ 64 * (ctr / (2 : Int) ^ FP_P) + (ctr % (2 : Int) ^ FP_P) / (2 : Int) ^ 320 := by
    have h384 : (2 : Int) ^ FP_P = (2 : Int) ^ 320 * (2 : Int) ^ 64 :=
      (two_pow_add_int_kl (by unfold FP_P; decide)).symm
    have heuc := Int.mul_ediv_add_emod ctr ((2 : Int) ^ FP_P)
    have h1 : ctr = (2 : Int) ^ 320 * ((2 : Int) ^ 64 * (ctr / (2 : Int) ^ FP_P)) + ctr % (2 : Int) ^ FP_P := by
      rw [← mul_assoc, ← h384]; exact heuc.symm
    conv_lhs => rw [h1]
    rw [Int.mul_add_ediv_left _ _ (two_pow_pos_int_kl 320).ne']
  have hmod_f : (ctr / (2 : Int) ^ 320) % (2 : Int) ^ 64 = (kleinF ctr : Int) := by
    rw [hdiv320, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hf_nn hf_lt_int]
    unfold kleinF; omega
  have hw5_nat : (rdW s (ptr + 40)).toNat = kleinF ctr := by
    have : ((rdW s (ptr + 40)).toNat : Int) = (kleinF ctr : Int) := by rw [← hmod64, hmod_f]
    exact_mod_cast this
  have hw5 : rdW s (ptr + 40) = BitVec.ofNat 64 (kleinF ctr) := by
    apply BitVec.eq_of_toNat_eq
    rw [hw5_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf_lt]
  exact ⟨hw6, hw5, hf_lt, hc0_abs⟩

/-- Helper: words `6..9` of a 28-word unsigned buffer equal `(x / 2^384) % 2^256`. -/
private theorem getU_28_mid4_eq {s : State} {ptr x : Nat}
    (hx : getU s ptr 28 = x) :
    getU s (ptr + 48) 4 = (x / 2 ^ FP_P) % 2 ^ 256 := by
  have h1 := getU_split s ptr 6 22
  rw [show 6 + 22 = 28 from rfl, show 64 * 6 = FP_P from rfl, show 8 * 6 = 48 from rfl, hx] at h1
  have hlo : getU s ptr 6 < 2 ^ FP_P := getU_lt s ptr 6
  have hdiv : x / 2 ^ FP_P = getU s (ptr + 48) 22 := by
    rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos FP_P), Nat.div_eq_of_lt hlo, zero_add]
  have h2 := getU_split s (ptr + 48) 4 18
  rw [show 4 + 18 = 22 from rfl, show 64 * 4 = 256 from rfl] at h2
  have hlo4 : getU s (ptr + 48) 4 < 2 ^ 256 := getU_lt s (ptr + 48) 4
  rw [hdiv, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo4]

/-- Geometric bound helper: `∑_{i=0}^{n-1} 2^i = 2^n - 1` in `ℤ`. -/
private theorem sum_two_pow_int (n : Nat) :
    ∑ i ∈ Finset.range n, (2 : Int) ^ i = (2 : Int) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Bound on `|kleinCenterInt MU pos m u cur|` when `∀ w > u, |cur w| ≤ 2^15 * 2^(m - 1 - w)`
and `∀ a b, |MU a b| ≤ 2^384`. -/
private theorem kleinCenterInt_abs_le {k : Nat} {MU : Nat → Nat → Int} {pos m u : Nat}
    {cur : Fin m → Int} (hstop : pos + m ≤ k) (hu : u < m)
    (hMU : ∀ a b, a < k → b < a → |MU a b| ≤ (2 : Int) ^ FP_P)
    (hcur : ∀ w : Fin m, u < w.val → |cur w| ≤ (2 : Int) ^ 17 * (2 : Int) ^ (m - 1 - w.val)) :
    |kleinCenterInt MU pos m u cur| ≤
      (2 : Int) ^ 17 * ((2 : Int) ^ (m - 1 - u) - 1) * (2 : Int) ^ FP_P := by
  unfold kleinCenterInt
  rw [abs_neg]
  have h1 : |∑ w : Fin m, if u < w.val then cur w * MU (pos + w.val) (pos + u) else 0| ≤
      ∑ w : Fin m, |if u < w.val then cur w * MU (pos + w.val) (pos + u) else 0| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ w : Fin m, |if u < w.val then cur w * MU (pos + w.val) (pos + u) else 0|) ≤
      ∑ w : Fin m, (if u < w.val then (2 : Int) ^ 17 * (2 : Int) ^ (m - 1 - w.val) * (2 : Int) ^ FP_P else 0) := by
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hlt
    · rw [abs_mul]
      exact mul_le_mul (hcur w hlt) (hMU (pos + w.val) (pos + u) (by omega) (by omega))
        (abs_nonneg _) (by positivity)
    · simp
  have h3 : (∑ w : Fin m, (if u < w.val then (2 : Int) ^ 17 * (2 : Int) ^ (m - 1 - w.val) * (2 : Int) ^ FP_P else 0)) =
      (2 : Int) ^ 17 * (∑ j ∈ Finset.range (m - 1 - u), (2 : Int) ^ j) * (2 : Int) ^ FP_P := by
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun w _ => m - 1 - w.val) ?_ ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_range]; omega
    · intro w1 hw1 w2 hw2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      have := w1.isLt; have := w2.isLt
      ext; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      refine ⟨⟨m - 1 - j, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro w _; rfl
  rw [h3, sum_two_pow_int] at h2
  exact h1.trans h2

-- =====================================================================
-- 3. Inner `v`-Loop (`2162..2227`)
-- =====================================================================

/-- Inner `v`-loop (`2162..2227`): subtracts `∑_{j=v}^{m-1} cur_j * MU[pos+j][pos+u]` from `CENTER`. -/
private theorem kl_v_loop {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {MU : Nat → Nat → Int} {pos m u : Nat} {cur : Fin m → Int}
    (hk1 : 1 ≤ k) (hstop : pos + m ≤ k) (hm : m ≤ AS18_BETA) (hu : u < m)
    (hMU_abs : ∀ a b, a < k → b < a → |MU a b| ≤ (2 : Int) ^ FP_P)
    (hcur_abs : ∀ w : Fin m, u < w.val → |cur w| ≤ (2 : Int) ^ 60) :
    ∀ (rem v : Nat) (s : State) (ctr0 : Int),
      v + rem = m → u < v →
      |ctr0| ≤ ((v - (u + 1) : Nat) : Int) * (2 : Int) ^ 444 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2162) →
      FPRegs al.bl.lay s →
      rdW s (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos →
      rdW s (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 m →
      rdW s (al.as18Base + OFF_AS18_U) = BitVec.ofNat 64 u →
      rdW s (al.as18Base + OFF_AS18_V) = BitVec.ofNat 64 v →
      (∀ w : Fin m, u < w.val → rdW s (al.curVecAddr w.val) = BitVec.ofInt 64 (cur w)) →
      (∀ w : Fin m, u < w.val → getS s (al.bl.lay.muAddr (pos + w.val) (pos + u)) FP_L_MU = MU (pos + w.val) (pos + u)) →
      getS s al.centerAddr FP_L_W = ctr0 →
      ∃ sf : State, GuardedRunsLe regions s sf (14 + rem * 700) (16 + rem * 800) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2228) ∧
        FPRegs al.bl.lay sf ∧
        sf.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
        MemExcept s sf (KlVMod al) ∧
        getS sf al.centerAddr FP_L_W =
          ctr0 - ∑ w : Fin m, if v ≤ w.val then cur w * MU (pos + w.val) (pos + u) else 0 := by
  have hkN := al.bl.lay.hkN
  have hlt_as18 := al.has18_lt
  have hw_pos := (al.hdr_word_ok (w := 7) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_m   := (al.hdr_word_ok (w := 8) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_u   := (al.hdr_word_ok (w := 12) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_v   := al.hdr_word_ok (w := 13) (by unfold AS18_HDR_WORDS; omega)
  have hbuf_ctr := al.center_ok
  have hbuf_t1  := al.tmp1_ok
  intro rem
  induction rem with
  | zero =>
    intro v s ctr0 hvm huv _ hpc hregs _ hm_w _ hv_w _ _ hctr
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2162) (by omega) hpc dec_2162
      (pc_jal_bwd (idx := 2162) (off := 2096204) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2163) (rd := .x5) (addr := al.as18Base + 104) (by omega) hpc1 dec_2163
      (by rw [hx28_1, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
      hw_v.toRead.1 hw_v.toRead.2.1 hw_v.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 2164) (rd := .x6) (addr := al.as18Base + 64) (by omega) hpc2 dec_2164
      (by rw [hr2 .x28 (by decide), hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
    have hslt_f : (BitVec.ofNat 64 v).slt (BitVec.ofNat 64 m) = false := by
      rw [BitVec.slt_eq_decide, bv64_toInt_ofNat (by unfold AS18_BETA at hm; omega),
          bv64_toInt_ofNat (by unfold AS18_BETA at hm; omega)]
      simp only [decide_eq_false_iff_not]; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (s := s3)
      (idx := 2165) (target := 2228) (by omega) hpc3 dec_2165
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, show al.as18Base + 104 = al.as18Base + OFF_AS18_V from rfl, hv_w,
              hx6_3, rdW_of_mem_eq (hm2.trans hm1), show al.as18Base + 64 = al.as18Base + OFF_AS18_M from rfl, hm_w, hslt_f, hpc3]
          simp [pc_branch_fwd (idx := 2165) (off := 252) (target := 2228) (by decide) (by omega)])
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hsum0 : (∑ w : Fin m, if v ≤ w.val then cur w * MU (pos + w.val) (pos + u) else 0) = 0 :=
      Finset.sum_eq_zero fun w _ => if_neg (by omega)
    refine ⟨s4, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4,
      FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr4 r).trans ((hr3 r hnr.2).trans (hr2 r hnr.1))) hregs1,
      (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)),
      MemExcept.of_mem_eq hm4_s _,
      by rw [getS_of_mem_eq hm4_s, hctr, hsum0, sub_zero]⟩
  | succ rem ih =>
    intro v s ctr0 hvm huv hctr0 hpc hregs hpos hm_w hu_w hv_w hcur hMU hctr
    have hv_lt : v < m := by omega
    let hv_fin : Fin m := ⟨v, hv_lt⟩
    -- 2162..2165: as18_get_base; ld v; ld m; bge (not taken since v < m)
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2162) (by omega) hpc dec_2162
      (pc_jal_bwd (idx := 2162) (off := 2096204) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2163) (rd := .x5) (addr := al.as18Base + 104) (by omega) hpc1 dec_2163
      (by rw [hx28_1, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
      hw_v.toRead.1 hw_v.toRead.2.1 hw_v.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 2164) (rd := .x6) (addr := al.as18Base + 64) (by omega) hpc2 dec_2164
      (by rw [hr2 .x28 (by decide), hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
    have hslt_t : (BitVec.ofNat 64 v).slt (BitVec.ofNat 64 m) = true := by
      rw [BitVec.slt_eq_decide, bv64_toInt_ofNat (by unfold AS18_BETA at hm; omega),
          bv64_toInt_ofNat (by unfold AS18_BETA at hm; omega)]
      simp only [decide_eq_true_eq]; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (s := s3)
      (idx := 2165) (target := 2166) (by omega) hpc3 dec_2165
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, show al.as18Base + 104 = al.as18Base + OFF_AS18_V from rfl, hv_w,
              hx6_3, rdW_of_mem_eq (hm2.trans hm1), show al.as18Base + 64 = al.as18Base + OFF_AS18_M from rfl, hm_w, hslt_t, hpc3]; simp)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1))
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 v := by
      rw [hr4 .x5, hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, show al.as18Base + 104 = al.as18Base + OFF_AS18_V from rfl, hv_w]
    have hregs4 : FPRegs al.bl.lay s4 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr4 r).trans ((hr3 r hnr.2).trans (hr2 r hnr.1))) hregs1
    -- 2166..2176: compute x11 = &MU[pos+v][pos+u]
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 2166) (rd := .x7) (addr := al.as18Base + 56) (by omega) hpc4 dec_2166
      (by rw [hx28_4, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hw_pos.1 hw_pos.2.1 hw_pos.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_add_bv_ex (regions := regions) (s := s5)
      (idx := 2167) (rd := .x6) (rs1 := .x7) (rs2 := .x5) (by omega) hpc5 dec_2167 (by decide)
    have hx6_val : s6.getReg .x6 = BitVec.ofNat 64 (pos + v) := by
      rw [hx6_6, hx7_5, rdW_of_mem_eq hm4_s, show al.as18Base + 56 = al.as18Base + OFF_AS18_POS from rfl, hpos,
          hr5 .x5 (by decide), hx5_4, ← BitVec.ofNat_add]
    obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ := step_addi_imm_kl (regions := regions) (s := s6)
      (idx := 2168) (rd := .x29) (rs1 := .x6) (imm := (4095 : BitVec 12)) (by omega) hpc6 dec_2168 (by decide)
    have hx29_val : s7.getReg .x29 = BitVec.ofNat 64 (pos + v - 1) := by
      rw [hx29_7, hx6_val, show signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) by decide]
      apply BitVec.eq_of_toNat_eq
      have h1 : 1 ≤ pos + v := by omega
      have h2 : pos + v < 2 ^ 64 := by unfold FP_N at hkN; omega
      have h3 : pos + v - 1 < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
          Nat.mod_eq_of_lt h3, show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 by decide]
      omega
    obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_mul_nat_ex (regions := regions) (s := s7)
      (idx := 2169) (rd := .x30) (rs1 := .x6) (rs2 := .x29) (a := pos + v) (b := pos + v - 1)
      (by omega) hpc7 dec_2169 ((hr7 .x6 (by decide)).trans hx6_val) hx29_val (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_srli_nat_ex (regions := regions) (s := s8)
      (idx := 2170) (rd := .x30) (rs1 := .x30) (a := (pos + v) * (pos + v - 1)) (sh := 1)
      (by omega) hpc8 dec_2170 hx30_8
      (by have h1 : pos + v ≤ 64 := by unfold FP_N at hkN; omega
          have h2 : (pos + v) * (pos + v - 1) ≤ 64 * 64 := Nat.mul_le_mul h1 (by omega)
          omega) (by decide) (by decide)
    have hx30_9_eq : s9.getReg .x30 = BitVec.ofNat 64 ((pos + v) * (pos + v - 1) / 2) := by
      simpa only [pow_one] using hx30_9
    obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
      (idx := 2171) (rd := .x29) (addr := al.as18Base + 96) (by omega) hpc9 dec_2171
      (by rw [hr9 .x28 (by decide), hr8 .x28 (by decide), hr7 .x28 (by decide), hr6 .x28 (by decide),
              hr5 .x28 (by decide), hx28_4, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl,
              bv64_add_sext12_nat (by decide)])
      hw_u.1 hw_u.2.1 hw_u.2.2 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx29_11, hr11⟩ := step_add_bv_ex (regions := regions) (s := s10)
      (idx := 2172) (rd := .x29) (rs1 := .x7) (rs2 := .x29) (by omega) hpc10 dec_2172 (by decide)
    have hx29_11_val : s11.getReg .x29 = BitVec.ofNat 64 (pos + u) := by
      rw [hx29_11, hr10 .x7 (by decide), hr9 .x7 (by decide), hr8 .x7 (by decide), hr7 .x7 (by decide),
          hr6 .x7 (by decide), hx7_5, rdW_of_mem_eq hm4_s, show al.as18Base + 56 = al.as18Base + OFF_AS18_POS from rfl, hpos,
          hx29_10, rdW_of_mem_eq (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4_s))))),
          show al.as18Base + 96 = al.as18Base + OFF_AS18_U from rfl, hu_w, ← BitVec.ofNat_add]
    obtain ⟨s12, r12, hpc12, hm12, hx30_12, hr12⟩ := step_add_bv_ex (regions := regions) (s := s11)
      (idx := 2173) (rd := .x30) (rs1 := .x30) (rs2 := .x29) (by omega) hpc11 dec_2173 (by decide)
    have hx30_12_val : s12.getReg .x30 = BitVec.ofNat 64 (al.bl.lay.muTriIdx (pos + v) (pos + u)) := by
      rw [hx30_12, hr11 .x30 (by decide), hr10 .x30 (by decide), hx30_9_eq, hx29_11_val, ← BitVec.ofNat_add]
      rfl
    obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_addi_nat_ex (regions := regions) (s := s12)
      (idx := 2174) (rd := .x29) (rs1 := .x0) (a := 0) (off := 56) (by omega) hpc12 dec_2174 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx30_14, hr14⟩ := step_mul_nat_ex (regions := regions) (s := s13)
      (idx := 2175) (rd := .x30) (rs1 := .x30) (rs2 := .x29)
      (a := al.bl.lay.muTriIdx (pos + v) (pos + u)) (b := 56)
      (by omega) hpc13 dec_2175 ((hr13 .x30 (by decide)).trans hx30_12_val) (by simpa using hx29_13) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx11_15, hr15⟩ := step_add_bv_ex (regions := regions) (s := s14)
      (idx := 2176) (rd := .x11) (rs1 := .x26) (rs2 := .x30) (by omega) hpc14 dec_2176 (by decide)
    have hx11_15_val : s15.getReg .x11 = BitVec.ofNat 64 (al.bl.lay.muAddr (pos + v) (pos + u)) := by
      have hx26_14 : s14.getReg .x26 = BitVec.ofNat 64 al.bl.lay.muBase := by
        rw [hr14 .x26 (by decide), hr13 .x26 (by decide), hr12 .x26 (by decide), hr11 .x26 (by decide),
            hr10 .x26 (by decide), hr9 .x26 (by decide), hr8 .x26 (by decide), hr7 .x26 (by decide),
            hr6 .x26 (by decide), hr5 .x26 (by decide)]; exact hregs4.hx26
      rw [hx11_15, hx26_14, hx30_14, ← BitVec.ofNat_add]; rfl
    have hm15_s : s15.mem = s.mem :=
      hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans
        (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4_s))))))))))
    have hx28_15 : s15.getReg .x28 = BitVec.ofNat 64 al.as18Base := by
      rw [hr15 .x28 (by decide), hr14 .x28 (by decide), hr13 .x28 (by decide), hr12 .x28 (by decide),
          hr11 .x28 (by decide), hr10 .x28 (by decide), hr9 .x28 (by decide), hr8 .x28 (by decide),
          hr7 .x28 (by decide), hr6 .x28 (by decide), hr5 .x28 (by decide)]; exact hx28_4
    have hregs15 : FPRegs al.bl.lay s15 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x11 ∧ r ≠ .x29 ∧ r ≠ .x30 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr15 r hnr.2.2.1).trans ((hr14 r hnr.2.2.2.2).trans ((hr13 r hnr.2.2.2.1).trans
        ((hr12 r hnr.2.2.2.2).trans ((hr11 r hnr.2.2.2.1).trans ((hr10 r hnr.2.2.2.1).trans
          ((hr9 r hnr.2.2.2.2).trans ((hr8 r hnr.2.2.2.2).trans ((hr7 r hnr.2.2.2.1).trans
            ((hr6 r hnr.1).trans (hr5 r hnr.2.1))))))))))) hregs4
    -- 2177..2182: x10 = tmp1Addr, x12 = 7, x13 = 14, call bi_sext (ret = 2183)
    obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_lui1_addi_add_kl (regions := regions) (s := s15)
      (idx := 2177) (imm := OFF_AS18_TMP1) (base := al.as18Base) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc15 hx28_15 dec_2177 dec_2178 dec_2179
    obtain ⟨s17, r17, hpc17, hm17, hx12_17, hr17⟩ := step_addi_nat_ex (regions := regions) (s := s16)
      (idx := 2180) (rd := .x12) (rs1 := .x0) (a := 0) (off := 7) (by omega) hpc16 dec_2180 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx13_18, hr18⟩ := step_addi_nat_ex (regions := regions) (s := s17)
      (idx := 2181) (rd := .x13) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc17 dec_2181 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx1_19, hr19⟩ := step_jal_ex (regions := regions) (s := s18)
      (idx := 2182) (rd := .x1) (off := (2091516 : BitVec 21)) (target := lbl_bi_sext) (by omega) hpc18 dec_2182
      (pc_jal_bwd (idx := 2182) (off := 2091516) (target := lbl_bi_sext) (by decide) (by decide) (by decide) (by decide)) (by decide)
    have hm19_s : s19.mem = s.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15_s)))
    have hregs19 : FPRegs al.bl.lay s19 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr19 r hnr.1).trans ((hr18 r hnr.2.2.2).trans ((hr17 r hnr.2.2.1).trans (hr16 r hnr.2.1)))) hregs15
    have hmu_disj : al.bl.lay.muAddr (pos + v) (pos + u) + 8 * 7 ≤ al.tmp1Addr := by
      have h1 := kl_muAddr_end_le_sbEnd al.bl.lay (a := pos + v) (b := pos + u) (by omega) (by omega)
      simp only [AS18Layout.tmp1Addr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, FP_L_MU] at h1 ⊢; omega
    obtain ⟨s20, r20, hpc20, hr20, hmem20, _, htmp1_20, _⟩ := run_bi_sext (regions := regions) (s := s19)
      (dst := al.tmp1Addr) (src := al.bl.lay.muAddr (pos + v) (pos + u)) (Ls := 7) (Ld := 14) (ret := 2183)
      hbuf_t1 (al.bl.lay.muAddr_ok (by omega) (by omega)).toRead (Or.inr (Or.inr hmu_disj))
      (by decide) (by decide) (by decide) (by decide) (by decide) hpc19 hx1_19
      (by rw [hr19 .x10 (by decide), hr18 .x10 (by decide), hr17 .x10 (by decide), hx10_16]; rfl)
      (by rw [hr19 .x11 (by decide), hr18 .x11 (by decide), hr17 .x11 (by decide), hr16 .x11 (by decide), hx11_15_val])
      (by rw [hr19 .x12 (by decide), hr18 .x12 (by decide)]; simpa using hx12_17)
      (by rw [hr19 .x13 (by decide)]; simpa using hx13_18)
    have hregs20 : FPRegs al.bl.lay s20 := FPRegs.of_sregs (fun r hr => hr20 r (by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs19
    have htmp1_mu : getS s20 al.tmp1Addr 14 = MU (pos + v) (pos + u) := by
      rw [htmp1_20 (by decide), getS_of_mem_eq hm19_s]; exact hMU hv_fin huv
    -- 2183..2188: as18_get_base; ld v; slli 3; add x28; ld x12, cur_vec[v]; bge x12, x0, kl_v_pos (2207)
    obtain ⟨s21, r21, hpc21, hm21, hx28_21, hr21⟩ := call_as18_get_base al hk1 (idx := 2183) (by omega) hpc20 dec_2183
      (pc_jal_bwd (idx := 2183) (off := 2096120) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs20
    have hregs21 := fpRegs_of_as18_get_base hr21 hregs20
    obtain ⟨s22, r22, hpc22, hm22, hx5_22, hr22⟩ := step_ld_ex (regions := regions) (s := s21)
      (idx := 2184) (rd := .x5) (addr := al.as18Base + 104) (by omega) hpc21 dec_2184
      (by rw [hx28_21, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
      hw_v.toRead.1 hw_v.toRead.2.1 hw_v.toRead.2.2 (by decide)
    have hx5_22_val : s22.getReg .x5 = BitVec.ofNat 64 v := by
      rw [hx5_22, rdW_of_mem_eq hm21,
          hmem20.rdW_eq (by simp only [AS18Layout.as18Base, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by simp only [AS18Layout.tmp1Addr, OFF_AS18_TMP1]; omega),
          rdW_of_mem_eq hm19_s]
      exact hv_w
    obtain ⟨s23, r23, hpc23, hm23, hx5_23, hr23⟩ := step_slli_nat_ex (regions := regions) (s := s22)
      (idx := 2185) (rd := .x5) (rs1 := .x5) (a := v) (sh := 3) (by omega) hpc22 dec_2185 hx5_22_val (by decide) (by decide)
    obtain ⟨s24, r24, hpc24, hm24, hx5_24, hr24⟩ := step_add_bv_ex (regions := regions) (s := s23)
      (idx := 2186) (rd := .x5) (rs1 := .x28) (rs2 := .x5) (by omega) hpc23 dec_2186 (by decide)
    have hx5_24_val : s24.getReg .x5 = BitVec.ofNat 64 (al.as18Base + 8 * v) := by
      rw [hx5_24, hr23 .x28 (by decide), hr22 .x28 (by decide), hx28_21, hx5_23,
          ← BitVec.ofNat_add, show v * 2 ^ 3 = 8 * v by ring]
    have hm44 : m ≤ 44 := hm
    have hw_cv := (al.curVec_word_ok (u := v) (by omega)).toRead
    obtain ⟨s25, r25, hpc25, hm25, hx12_25, hr25⟩ := step_ld_ex (regions := regions) (s := s24)
      (idx := 2187) (rd := .x12) (addr := al.curVecAddr v) (by omega) hpc24 dec_2187
      (by rw [hx5_24_val, show (256 : BitVec 12) = BitVec.ofNat 12 256 from rfl, bv64_add_sext12_nat (by decide)]
          exact congrArg (BitVec.ofNat 64) (by simp only [AS18Layout.curVecAddr, OFF_AS18_CUR_VEC]; omega))
      hw_cv.1 hw_cv.2.1 hw_cv.2.2 (by decide)
    have hm25_20 : s25.mem = s20.mem := hm25.trans (hm24.trans (hm23.trans (hm22.trans hm21)))
    have hx12_25_val : s25.getReg .x12 = BitVec.ofInt 64 (cur hv_fin) := by
      rw [hx12_25, rdW_of_mem_eq (hm24.trans (hm23.trans (hm22.trans hm21))),
          hmem20.rdW_eq (by simp only [AS18Layout.curVecAddr, AS18Layout.as18Base, OFF_AS18_CUR_VEC, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by simp only [AS18Layout.curVecAddr, AS18Layout.tmp1Addr, OFF_AS18_CUR_VEC, OFF_AS18_TMP1]; omega),
          rdW_of_mem_eq hm19_s]
      exact hcur hv_fin huv
    have hx28_25 : s25.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr25 .x28 (by decide)).trans ((hr24 .x28 (by decide)).trans ((hr23 .x28 (by decide)).trans ((hr22 .x28 (by decide)).trans hx28_21)))
    have hregs25 : FPRegs al.bl.lay s25 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr25 r hnr.2).trans ((hr24 r hnr.1).trans ((hr23 r hnr.1).trans (hr22 r hnr.1)))) hregs21
    -- Chain 2162..2188
    have hr_1_25 : GuardedRunsLe regions s s25 190 210 := by
      have ha := (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4))
      have hb := (((((((((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
        (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
        (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
        (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15))
      have hc := (((r16.thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19))
      have hd := ((((r21.thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25))
      exact ((((ha.thenDo hb).thenDo hc).thenDo r20).thenDo hd).mono (by decide) (by decide)
    have hcur_v_abs : |cur hv_fin| ≤ (2 : Int) ^ 60 := hcur_abs hv_fin huv
    have hmu_v_abs : |MU (pos + v) (pos + u)| ≤ (2 : Int) ^ FP_P := hMU_abs (pos + v) (pos + u) (by omega) (by omega)
    have hprod_abs : |cur hv_fin * MU (pos + v) (pos + u)| ≤ (2 : Int) ^ 444 := by
      rw [abs_mul]
      calc |cur hv_fin| * |MU (pos + v) (pos + u)|
          ≤ (2 : Int) ^ 60 * (2 : Int) ^ FP_P := mul_le_mul hcur_v_abs hmu_v_abs (abs_nonneg _) (by positivity)
        _ = (2 : Int) ^ 444 := two_pow_add_int_kl (by unfold FP_P; decide)
    have hctr_25 : getS s25 al.centerAddr FP_L_W = ctr0 := by
      rw [getS_of_mem_eq hm25_20,
          getS_of_rdW_eq (fun j hj => hmem20.rdW_eq
            (by simp only [AS18Layout.centerAddr, AS18Layout.as18Base, OFF_AS18_CENTER, FP_L_W, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hj ⊢; omega)
            (by simp only [AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_CENTER, OFF_AS18_TMP1, FP_L_W] at hj ⊢; omega)),
          getS_of_mem_eq hm19_s, hctr]
    have htmp1_25 : getS s25 al.tmp1Addr FP_L_W = MU (pos + v) (pos + u) := by
      rw [getS_of_mem_eq hm25_20]; exact htmp1_mu
    have hctr_next_abs : |ctr0 - cur hv_fin * MU (pos + v) (pos + u)| ≤
        ((v + 1 - (u + 1) : Nat) : Int) * (2 : Int) ^ 444 := by
      have h1 : |ctr0 - cur hv_fin * MU (pos + v) (pos + u)| ≤ |ctr0| + |cur hv_fin * MU (pos + v) (pos + u)| :=
        abs_sub _ _
      have h2 : ((v + 1 - (u + 1) : Nat) : Int) = ((v - (u + 1) : Nat) : Int) + 1 := by omega
      rw [h2]; nlinarith
    have hctr_fit : -((2 : Int) ^ (64 * 14 - 1)) ≤ ctr0 - cur hv_fin * MU (pos + v) (pos + u) ∧
        ctr0 - cur hv_fin * MU (pos + v) (pos + u) < (2 : Int) ^ (64 * 14 - 1) := by
      have h1 : ((v + 1 - (u + 1) : Nat) : Int) ≤ 44 := by omega
      have h2 : (44 : Int) * (2 : Int) ^ 444 < (2 : Int) ^ (64 * 14 - 1) := by
        have hlt1 : (44 : Int) < (2 : Int) ^ 6 := by decide
        have h3 : (2 : Int) ^ 6 * (2 : Int) ^ 444 = (2 : Int) ^ 450 := two_pow_add_int_kl (by decide)
        have h4 : (2 : Int) ^ 450 ≤ (2 : Int) ^ (64 * 14 - 1) := pow_le_pow_right₀ (by decide) (by decide)
        calc (44 : Int) * (2 : Int) ^ 444 < (2 : Int) ^ 6 * (2 : Int) ^ 444 :=
              mul_lt_mul_of_pos_right hlt1 (two_pow_pos_int_kl 444)
          _ = (2 : Int) ^ 450 := h3
          _ ≤ (2 : Int) ^ (64 * 14 - 1) := h4
      have hle44 : |ctr0 - cur hv_fin * MU (pos + v) (pos + u)| < (2 : Int) ^ (64 * 14 - 1) :=
        lt_of_le_of_lt (hctr_next_abs.trans (mul_le_mul_of_nonneg_right h1 (two_pow_pos_int_kl 444).le)) h2
      have h3 := abs_lt.mp hle44
      exact ⟨h3.1.le, h3.2⟩
    have hprod_fit : -((2 : Int) ^ (64 * 14 - 1)) ≤ |cur hv_fin| * MU (pos + v) (pos + u) ∧
        |cur hv_fin| * MU (pos + v) (pos + u) < (2 : Int) ^ (64 * 14 - 1) := by
      have h1 : |(|cur hv_fin| * MU (pos + v) (pos + u))| ≤ (2 : Int) ^ 444 := by
        rw [abs_mul, abs_abs]; rw [abs_mul] at hprod_abs; exact hprod_abs
      have h2 : (2 : Int) ^ 444 < (2 : Int) ^ (64 * 14 - 1) := pow_lt_pow_right₀ (by decide) (by decide)
      have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
      exact ⟨h3.1.le, h3.2⟩
    -- Branch on sign of cur[v] at 2188 -> converge at 2223 (kl_v_next)
    have hjoin : ∃ sJ : State, GuardedRunsLe regions s25 sJ 480 550 ∧
        sJ.pc = BitVec.ofNat 64 (4096 + 4 * 2223) ∧
        FPRegs al.bl.lay sJ ∧
        MemExcept s25 sJ (fun a => InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W) ∨
          InRange a al.tmp1Addr (al.tmp1Addr + 8 * FP_L_W)) ∧
        getS sJ al.centerAddr FP_L_W = ctr0 - cur hv_fin * MU (pos + v) (pos + u) := by
      have htoInt_c : (BitVec.ofInt 64 (cur hv_fin)).toInt = cur hv_fin :=
        bv64_toInt_ofInt_kl (by have := (abs_le.mp hcur_v_abs).1; omega)
          (by have := (abs_le.mp hcur_v_abs).2; omega)
      by_cases hneg : cur hv_fin < 0
      · -- cur[v] < 0: branch NOT taken (2188 -> 2189), negate, bi_mul_small, bi_add, J 2223
        have hslt_t : (BitVec.ofInt 64 (cur hv_fin)).slt 0#64 = true := by
          rw [BitVec.slt_eq_decide, htoInt_c, show (0#64).toInt = 0 by decide]; simp [hneg]
        obtain ⟨s26, r26, hpc26, hm26, hr26⟩ := step_bge_ex (regions := regions) (s := s25)
          (idx := 2188) (target := 2189) (by omega) hpc25 dec_2188
          (by dsimp only [execInstrBr]; rw [hx12_25_val, getReg_x0, hslt_t, hpc25]; simp)
        obtain ⟨s27, r27, hpc27, hm27, hx12_27, hr27⟩ := step_sub_bv_kl (regions := regions) (s := s26)
          (idx := 2189) (rd := .x12) (rs1 := .x0) (rs2 := .x12) (by omega) hpc26 dec_2189 (by decide)
        have hx12_27_val : s27.getReg .x12 = BitVec.ofNat 64 (-cur hv_fin).toNat := by
          rw [hx12_27, getReg_x0, hr26 .x12, hx12_25_val, BitVec.zero_sub, ← BitVec.ofInt_neg,
              show -cur hv_fin = ((-cur hv_fin).toNat : Int) by omega, BitVec.ofInt_natCast]; rfl
        obtain ⟨s28, r28, hpc28, hm28, hx10_28, hr28⟩ := step_lui1_addi_add_kl (regions := regions) (s := s27)
          (idx := 2190) (imm := OFF_AS18_TMP1) (base := al.as18Base) (rd := .x10)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpc27
          ((hr27 .x28 (by decide)).trans ((hr26 .x28).trans hx28_25)) dec_2190 dec_2191 dec_2192
        obtain ⟨s29, r29, hpc29, hm29, hx11_29, hr29⟩ := step_addi_imm_kl (regions := regions) (s := s28)
          (idx := 2193) (rd := .x11) (rs1 := .x10) (imm := 0) (by omega) hpc28 dec_2193 (by decide)
        obtain ⟨s30, r30, hpc30, hm30, hx13_30, hr30⟩ := step_addi_nat_ex (regions := regions) (s := s29)
          (idx := 2194) (rd := .x13) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc29 dec_2194 (getReg_x0 _)
          (by decide) (by decide) (by decide)
        obtain ⟨s31, r31, hpc31, hm31, hx1_31, hr31⟩ := step_jal_ex (regions := regions) (s := s30)
          (idx := 2195) (rd := .x1) (off := (2091400 : BitVec 21)) (target := lbl_bi_mul_small) (by omega) hpc30 dec_2195
          (pc_jal_bwd (idx := 2195) (off := 2091400) (target := lbl_bi_mul_small) (by decide) (by decide) (by decide) (by decide)) (by decide)
        have hm31_25 : s31.mem = s25.mem := hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans hm26))))
        have hregs31 : FPRegs al.bl.lay s31 := FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hr31 r hnr.1).trans ((hr30 r hnr.2.2.2.2).trans ((hr29 r hnr.2.2.1).trans
            ((hr28 r hnr.2.1).trans ((hr27 r hnr.2.2.2.1).trans (hr26 r)))))) hregs25
        have hneg_lt : (-cur hv_fin).toNat < 2 ^ 63 := by have := (abs_le.mp hcur_v_abs).1; omega
        have hm_toNat : (BitVec.ofNat 64 (-cur hv_fin).toNat).toNat = (-cur hv_fin).toNat := by
          have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        obtain ⟨s32, r32, hpc32, hr32, hmem32, hmul32⟩ := run_bi_mul_small (regions := regions) (s := s31)
          (dst := al.tmp1Addr) (pa := al.tmp1Addr) (m := BitVec.ofNat 64 (-cur hv_fin).toNat) (L2 := 14) (ret := 2196)
          hbuf_t1 hbuf_t1.toRead (Or.inl rfl) (by decide) (by decide) hpc31 hx1_31
          (by rw [hr31 .x10 (by decide), hr30 .x10 (by decide), hr29 .x10 (by decide), hx10_28]; rfl)
          (by rw [hr31 .x11 (by decide), hr30 .x11 (by decide), hx11_29, hx10_28, sext12_zero, BitVec.add_zero]; rfl)
          (by rw [hr31 .x12 (by decide), hr30 .x12 (by decide), hr29 .x12 (by decide), hr28 .x12 (by decide), hx12_27_val])
          (by rw [hr31 .x13 (by decide)]; simpa using hx13_30)
        have hregs32 : FPRegs al.bl.lay s32 := FPRegs.of_sregs (fun r hr => hr32 r (by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs31
        have htmp1_32 : getS s32 al.tmp1Addr 14 = -(cur hv_fin * MU (pos + v) (pos + u)) := by
          have h14 : (14 : Nat) = FP_L_W := rfl
          have hlo : -((2 : Int) ^ (64 * 14 - 1)) ≤ getS s31 al.tmp1Addr 14 * ((BitVec.ofNat 64 (-cur hv_fin).toNat).toNat : Int) := by
            rw [hm_toNat, getS_of_mem_eq hm31_25, h14, htmp1_25, show ((-cur hv_fin).toNat : Int) = |cur hv_fin| by rw [abs_of_neg hneg]; omega,
                mul_comm (MU (pos + v) (pos + u)) |cur hv_fin|]
            exact hprod_fit.1
          have hhi : getS s31 al.tmp1Addr 14 * ((BitVec.ofNat 64 (-cur hv_fin).toNat).toNat : Int) < (2 : Int) ^ (64 * 14 - 1) := by
            rw [hm_toNat, getS_of_mem_eq hm31_25, h14, htmp1_25, show ((-cur hv_fin).toNat : Int) = |cur hv_fin| by rw [abs_of_neg hneg]; omega,
                mul_comm (MU (pos + v) (pos + u)) |cur hv_fin|]
            exact hprod_fit.2
          have hres := getS_mul_small_of_mod (L := 14) (by decide) hmul32 hlo hhi
          rw [hres, hm_toNat, getS_of_mem_eq hm31_25, h14, htmp1_25, show ((-cur hv_fin).toNat : Int) = -cur hv_fin by omega]; ring
        -- 2196..2206: as18_get_base; bi_add(center, center, tmp1, 14); J 2223
        obtain ⟨s33, r33, hpc33, hm33, hx28_33, hr33⟩ := call_as18_get_base al hk1 (idx := 2196) (by omega) hpc32 dec_2196
          (pc_jal_bwd (idx := 2196) (off := 2096068) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs32
        have hregs33 := fpRegs_of_as18_get_base hr33 hregs32
        obtain ⟨s34, r34, hpc34, hm34, hx10_34, hr34⟩ := step_lui1_addi_add_kl (regions := regions) (s := s33)
          (idx := 2197) (imm := OFF_AS18_CENTER) (base := al.as18Base) (rd := .x10)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpc33 hx28_33 dec_2197 dec_2198 dec_2199
        obtain ⟨s35, r35, hpc35, hm35, hx11_35, hr35⟩ := step_addi_imm_kl (regions := regions) (s := s34)
          (idx := 2200) (rd := .x11) (rs1 := .x10) (imm := 0) (by omega) hpc34 dec_2200 (by decide)
        obtain ⟨s36, r36, hpc36, hm36, hx12_36, hr36⟩ := step_lui1_addi_add_kl (regions := regions) (s := s35)
          (idx := 2201) (imm := OFF_AS18_TMP1) (base := al.as18Base) (rd := .x12)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpc35
          ((hr35 .x28 (by decide)).trans ((hr34 .x28 (by decide)).trans hx28_33)) dec_2201 dec_2202 dec_2203
        obtain ⟨s37, r37, hpc37, hm37, hx13_37, hr37⟩ := step_addi_nat_ex (regions := regions) (s := s36)
          (idx := 2204) (rd := .x13) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc36 dec_2204 (getReg_x0 _)
          (by decide) (by decide) (by decide)
        obtain ⟨s38, r38, hpc38, hm38, hx1_38, hr38⟩ := step_jal_ex (regions := regions) (s := s37)
          (idx := 2205) (rd := .x1) (off := (2088864 : BitVec 21)) (target := lbl_bi_add) (by omega) hpc37 dec_2205
          (pc_jal_bwd (idx := 2205) (off := 2088864) (target := lbl_bi_add) (by decide) (by decide) (by decide) (by decide)) (by decide)
        have hm38_32 : s38.mem = s32.mem := hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans hm33))))
        have hregs38 : FPRegs al.bl.lay s38 := FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hr38 r hnr.1).trans ((hr37 r hnr.2.2.2.2).trans ((hr36 r hnr.2.2.2.1).trans
            ((hr35 r hnr.2.2.1).trans (hr34 r hnr.2.1))))) hregs33
        have hctr_38 : getS s38 al.centerAddr 14 = ctr0 := by
          rw [getS_of_mem_eq hm38_32,
              getS_of_rdW_eq (fun j hj => hmem32.rdW_eq
                (by simp only [AS18Layout.centerAddr, AS18Layout.as18Base, OFF_AS18_CENTER, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hj ⊢; omega)
                (by simp only [AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_CENTER, OFF_AS18_TMP1] at hj ⊢; omega)),
              getS_of_mem_eq hm31_25, show (14 : Nat) = FP_L_W from rfl, hctr_25]
        have htmp1_38 : getS s38 al.tmp1Addr 14 = -(cur hv_fin * MU (pos + v) (pos + u)) := by
          rw [getS_of_mem_eq hm38_32, htmp1_32]
        obtain ⟨s39, r39, hpc39, hr39, hmem39, hadd_39⟩ := run_bi_add (regions := regions) (s := s38)
          (dst := al.centerAddr) (pa := al.centerAddr) (pb := al.tmp1Addr) (L := 14) (ret := 2206)
          hbuf_ctr hbuf_ctr.toRead hbuf_t1.toRead (Or.inl rfl)
          (Or.inr (Or.inl (by simp only [AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_CENTER, OFF_AS18_TMP1]; omega)))
          (by decide) (by decide) hpc38 hx1_38
          (by rw [hr38 .x10 (by decide), hr37 .x10 (by decide), hr36 .x10 (by decide), hr35 .x10 (by decide), hx10_34]; rfl)
          (by rw [hr38 .x11 (by decide), hr37 .x11 (by decide), hr36 .x11 (by decide), hx11_35, hx10_34, sext12_zero, BitVec.add_zero]; rfl)
          (by rw [hr38 .x12 (by decide), hr37 .x12 (by decide), hx12_36]; rfl)
          (by rw [hr38 .x13 (by decide)]; simpa using hx13_37)
        have hctr_39 : getS s39 al.centerAddr 14 = ctr0 - cur hv_fin * MU (pos + v) (pos + u) := by
          have hval : getS s38 al.centerAddr 14 + getS s38 al.tmp1Addr 14 = ctr0 - cur hv_fin * MU (pos + v) (pos + u) := by
            rw [hctr_38, htmp1_38, ← sub_eq_add_neg]
          rw [← hval]
          exact getS_add_of_nat_mod_kl (M := 14) (by decide) hadd_39 (by rw [hval]; exact hctr_fit.1) (by rw [hval]; exact hctr_fit.2)
        obtain ⟨s40, r40, hpc40, hm40, hr40⟩ := step_j_ex (regions := regions) (s := s39)
          (idx := 2206) (target := 2223) (off := (68 : BitVec 21)) (by omega) hpc39 dec_2206
          (pc_jal_fwd (idx := 2206) (off := 68) (target := 2223) (by decide) (by decide))
        have hmem_25_40 : MemExcept s25 s40 (fun a => InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W) ∨
            InRange a al.tmp1Addr (al.tmp1Addr + 8 * FP_L_W)) :=
          ((MemExcept.of_mem_eq hm31_25 _).trans ((MemExcept.of_memOnlyIn_range hmem32).mono fun a ha => Or.inr ha)).trans
            ((MemExcept.of_mem_eq hm38_32 _).trans (((MemExcept.of_memOnlyIn_range hmem39).mono fun a ha => Or.inl ha).trans (MemExcept.of_mem_eq hm40 _)))
        have hr_a := ((((((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo r28).thenDo (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31))
        have hr_b := (((((r33.thenDo r34).thenDo (GuardedRunsLe.of_exact r35)).thenDo
          r36).thenDo (GuardedRunsLe.of_exact r37)).thenDo (GuardedRunsLe.of_exact r38))
        refine ⟨s40, ((((hr_a.thenDo r32).thenDo hr_b).thenDo r39).thenDo (GuardedRunsLe.of_exact r40)).mono (by decide) (by decide),
          hpc40,
          FPRegs.of_sregs (fun r hr => (hr40 r).trans (hr39 r (by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs38,
          hmem_25_40,
          by rw [getS_of_mem_eq hm40, show FP_L_W = 14 from rfl, hctr_39]⟩
      · -- cur[v] ≥ 0: branch TAKEN (2188 -> 2207), bi_mul_small, bi_sub, fall through to 2223
        have hnn : 0 ≤ cur hv_fin := by omega
        have hslt_f : (BitVec.ofInt 64 (cur hv_fin)).slt 0#64 = false := by
          rw [BitVec.slt_eq_decide, htoInt_c, show (0#64).toInt = 0 by decide]; simp [hneg]
        obtain ⟨s26, r26, hpc26, hm26, hr26⟩ := step_bge_ex (regions := regions) (s := s25)
          (idx := 2188) (target := 2207) (by omega) hpc25 dec_2188
          (by dsimp only [execInstrBr]; rw [hx12_25_val, getReg_x0, hslt_f, hpc25]
              simp [pc_branch_fwd (idx := 2188) (off := 76) (target := 2207) (by decide) (by omega)])
        have hx12_26_val : s26.getReg .x12 = BitVec.ofNat 64 (cur hv_fin).toNat := by
          rw [hr26 .x12, hx12_25_val, show cur hv_fin = ((cur hv_fin).toNat : Int) by omega, BitVec.ofInt_natCast]; rfl
        obtain ⟨s28, r28, hpc28, hm28, hx10_28, hr28⟩ := step_lui1_addi_add_kl (regions := regions) (s := s26)
          (idx := 2207) (imm := OFF_AS18_TMP1) (base := al.as18Base) (rd := .x10)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpc26
          ((hr26 .x28).trans hx28_25) dec_2207 dec_2208 dec_2209
        obtain ⟨s29, r29, hpc29, hm29, hx11_29, hr29⟩ := step_addi_imm_kl (regions := regions) (s := s28)
          (idx := 2210) (rd := .x11) (rs1 := .x10) (imm := 0) (by omega) hpc28 dec_2210 (by decide)
        obtain ⟨s30, r30, hpc30, hm30, hx13_30, hr30⟩ := step_addi_nat_ex (regions := regions) (s := s29)
          (idx := 2211) (rd := .x13) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc29 dec_2211 (getReg_x0 _)
          (by decide) (by decide) (by decide)
        obtain ⟨s31, r31, hpc31, hm31, hx1_31, hr31⟩ := step_jal_ex (regions := regions) (s := s30)
          (idx := 2212) (rd := .x1) (off := (2091332 : BitVec 21)) (target := lbl_bi_mul_small) (by omega) hpc30 dec_2212
          (pc_jal_bwd (idx := 2212) (off := 2091332) (target := lbl_bi_mul_small) (by decide) (by decide) (by decide) (by decide)) (by decide)
        have hm31_25 : s31.mem = s25.mem := hm31.trans (hm30.trans (hm29.trans (hm28.trans hm26)))
        have hregs31 : FPRegs al.bl.lay s31 := FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x13 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hr31 r hnr.1).trans ((hr30 r hnr.2.2.2).trans ((hr29 r hnr.2.2.1).trans
            ((hr28 r hnr.2.1).trans (hr26 r))))) hregs25
        have hpos_lt : (cur hv_fin).toNat < 2 ^ 63 := by have := (abs_le.mp hcur_v_abs).2; omega
        have hm_toNat : (BitVec.ofNat 64 (cur hv_fin).toNat).toNat = (cur hv_fin).toNat := by
          have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        obtain ⟨s32, r32, hpc32, hr32, hmem32, hmul32⟩ := run_bi_mul_small (regions := regions) (s := s31)
          (dst := al.tmp1Addr) (pa := al.tmp1Addr) (m := BitVec.ofNat 64 (cur hv_fin).toNat) (L2 := 14) (ret := 2213)
          hbuf_t1 hbuf_t1.toRead (Or.inl rfl) (by decide) (by decide) hpc31 hx1_31
          (by rw [hr31 .x10 (by decide), hr30 .x10 (by decide), hr29 .x10 (by decide), hx10_28]; rfl)
          (by rw [hr31 .x11 (by decide), hr30 .x11 (by decide), hx11_29, hx10_28, sext12_zero, BitVec.add_zero]; rfl)
          (by rw [hr31 .x12 (by decide), hr30 .x12 (by decide), hr29 .x12 (by decide), hr28 .x12 (by decide), hx12_26_val])
          (by rw [hr31 .x13 (by decide)]; simpa using hx13_30)
        have hregs32 : FPRegs al.bl.lay s32 := FPRegs.of_sregs (fun r hr => hr32 r (by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs31
        have htmp1_32 : getS s32 al.tmp1Addr 14 = cur hv_fin * MU (pos + v) (pos + u) := by
          have h14 : (14 : Nat) = FP_L_W := rfl
          have hlo : -((2 : Int) ^ (64 * 14 - 1)) ≤ getS s31 al.tmp1Addr 14 * ((BitVec.ofNat 64 (cur hv_fin).toNat).toNat : Int) := by
            rw [hm_toNat, getS_of_mem_eq hm31_25, h14, htmp1_25, show ((cur hv_fin).toNat : Int) = |cur hv_fin| by rw [abs_of_nonneg hnn]; omega,
                mul_comm (MU (pos + v) (pos + u)) |cur hv_fin|]
            exact hprod_fit.1
          have hhi : getS s31 al.tmp1Addr 14 * ((BitVec.ofNat 64 (cur hv_fin).toNat).toNat : Int) < (2 : Int) ^ (64 * 14 - 1) := by
            rw [hm_toNat, getS_of_mem_eq hm31_25, h14, htmp1_25, show ((cur hv_fin).toNat : Int) = |cur hv_fin| by rw [abs_of_nonneg hnn]; omega,
                mul_comm (MU (pos + v) (pos + u)) |cur hv_fin|]
            exact hprod_fit.2
          have hres := getS_mul_small_of_mod (L := 14) (by decide) hmul32 hlo hhi
          rw [hres, hm_toNat, getS_of_mem_eq hm31_25, h14, htmp1_25, show ((cur hv_fin).toNat : Int) = cur hv_fin by omega]; ring
        -- 2213..2222: as18_get_base; bi_sub(center, center, tmp1, 14) -> returns to 2223!
        obtain ⟨s33, r33, hpc33, hm33, hx28_33, hr33⟩ := call_as18_get_base al hk1 (idx := 2213) (by omega) hpc32 dec_2213
          (pc_jal_bwd (idx := 2213) (off := 2096000) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs32
        have hregs33 := fpRegs_of_as18_get_base hr33 hregs32
        obtain ⟨s34, r34, hpc34, hm34, hx10_34, hr34⟩ := step_lui1_addi_add_kl (regions := regions) (s := s33)
          (idx := 2214) (imm := OFF_AS18_CENTER) (base := al.as18Base) (rd := .x10)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpc33 hx28_33 dec_2214 dec_2215 dec_2216
        obtain ⟨s35, r35, hpc35, hm35, hx11_35, hr35⟩ := step_addi_imm_kl (regions := regions) (s := s34)
          (idx := 2217) (rd := .x11) (rs1 := .x10) (imm := 0) (by omega) hpc34 dec_2217 (by decide)
        obtain ⟨s36, r36, hpc36, hm36, hx12_36, hr36⟩ := step_lui1_addi_add_kl (regions := regions) (s := s35)
          (idx := 2218) (imm := OFF_AS18_TMP1) (base := al.as18Base) (rd := .x12)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpc35
          ((hr35 .x28 (by decide)).trans ((hr34 .x28 (by decide)).trans hx28_33)) dec_2218 dec_2219 dec_2220
        obtain ⟨s37, r37, hpc37, hm37, hx13_37, hr37⟩ := step_addi_nat_ex (regions := regions) (s := s36)
          (idx := 2221) (rd := .x13) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc36 dec_2221 (getReg_x0 _)
          (by decide) (by decide) (by decide)
        obtain ⟨s38, r38, hpc38, hm38, hx1_38, hr38⟩ := step_jal_ex (regions := regions) (s := s37)
          (idx := 2222) (rd := .x1) (off := (2088868 : BitVec 21)) (target := lbl_bi_sub) (by omega) hpc37 dec_2222
          (pc_jal_bwd (idx := 2222) (off := 2088868) (target := lbl_bi_sub) (by decide) (by decide) (by decide) (by decide)) (by decide)
        have hm38_32 : s38.mem = s32.mem := hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans hm33))))
        have hregs38 : FPRegs al.bl.lay s38 := FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hr38 r hnr.1).trans ((hr37 r hnr.2.2.2.2).trans ((hr36 r hnr.2.2.2.1).trans
            ((hr35 r hnr.2.2.1).trans (hr34 r hnr.2.1))))) hregs33
        have hctr_38 : getS s38 al.centerAddr 14 = ctr0 := by
          rw [getS_of_mem_eq hm38_32,
              getS_of_rdW_eq (fun j hj => hmem32.rdW_eq
                (by simp only [AS18Layout.centerAddr, AS18Layout.as18Base, OFF_AS18_CENTER, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hj ⊢; omega)
                (by simp only [AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_CENTER, OFF_AS18_TMP1] at hj ⊢; omega)),
              getS_of_mem_eq hm31_25, show (14 : Nat) = FP_L_W from rfl, hctr_25]
        have htmp1_38 : getS s38 al.tmp1Addr 14 = cur hv_fin * MU (pos + v) (pos + u) := by
          rw [getS_of_mem_eq hm38_32, htmp1_32]
        obtain ⟨s39, r39, hpc39, hr39, hmem39, hsub_39⟩ := run_bi_sub (regions := regions) (s := s38)
          (dst := al.centerAddr) (pa := al.centerAddr) (pb := al.tmp1Addr) (L := 14) (ret := 2223)
          hbuf_ctr hbuf_ctr.toRead hbuf_t1.toRead (Or.inl rfl)
          (Or.inr (Or.inl (by simp only [AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_CENTER, OFF_AS18_TMP1]; omega)))
          (by decide) (by decide) hpc38 hx1_38
          (by rw [hr38 .x10 (by decide), hr37 .x10 (by decide), hr36 .x10 (by decide), hr35 .x10 (by decide), hx10_34]; rfl)
          (by rw [hr38 .x11 (by decide), hr37 .x11 (by decide), hr36 .x11 (by decide), hx11_35, hx10_34, sext12_zero, BitVec.add_zero]; rfl)
          (by rw [hr38 .x12 (by decide), hr37 .x12 (by decide), hx12_36]; rfl)
          (by rw [hr38 .x13 (by decide)]; simpa using hx13_37)
        have hctr_39 : getS s39 al.centerAddr 14 = ctr0 - cur hv_fin * MU (pos + v) (pos + u) := by
          have hval : getS s38 al.centerAddr 14 - getS s38 al.tmp1Addr 14 = ctr0 - cur hv_fin * MU (pos + v) (pos + u) := by
            rw [hctr_38, htmp1_38]
          rw [← hval]
          exact getS_sub_of_mod (M := 14) (by decide) hsub_39 (by rw [hval]; exact hctr_fit.1) (by rw [hval]; exact hctr_fit.2)
        have hmem_25_39 : MemExcept s25 s39 (fun a => InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W) ∨
            InRange a al.tmp1Addr (al.tmp1Addr + 8 * FP_L_W)) :=
          ((MemExcept.of_mem_eq hm31_25 _).trans ((MemExcept.of_memOnlyIn_range hmem32).mono fun a ha => Or.inr ha)).trans
            ((MemExcept.of_mem_eq hm38_32 _).trans ((MemExcept.of_memOnlyIn_range hmem39).mono fun a ha => Or.inl ha))
        have hr_a := (((((GuardedRunsLe.of_exact r26).thenDo r28).thenDo (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31))
        have hr_b := (((((r33.thenDo r34).thenDo (GuardedRunsLe.of_exact r35)).thenDo
          r36).thenDo (GuardedRunsLe.of_exact r37)).thenDo (GuardedRunsLe.of_exact r38))
        refine ⟨s39, (((hr_a.thenDo r32).thenDo hr_b).thenDo r39).mono (by decide) (by decide),
          hpc39,
          FPRegs.of_sregs (fun r hr => hr39 r (by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs38,
          hmem_25_39,
          by rw [show FP_L_W = 14 from rfl, hctr_39]⟩
    -- 2223..2227: as18_get_base; v += 1; J 2162
    obtain ⟨sJ, rJ, hpcJ, hregsJ, hmemJ, hctrJ⟩ := hjoin
    have hmem_s_J_ct : MemExcept s sJ (fun a => InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W) ∨
        InRange a al.tmp1Addr (al.tmp1Addr + 8 * FP_L_W)) :=
      ((MemExcept.of_mem_eq hm19_s _).trans ((MemExcept.of_memOnlyIn_range hmem20).mono fun a ha => Or.inr ha)).trans
        ((MemExcept.of_mem_eq hm25_20 _).trans hmemJ)
    obtain ⟨s41, r41, hpc41, hm41, hx28_41, hr41⟩ := call_as18_get_base al hk1 (idx := 2223) (by omega) hpcJ dec_2223
      (pc_jal_bwd (idx := 2223) (off := 2095960) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregsJ
    have hregs41 := fpRegs_of_as18_get_base hr41 hregsJ
    obtain ⟨s42, r42, hpc42, hm42, hx5_42, hr42⟩ := step_ld_ex (regions := regions) (s := s41)
      (idx := 2224) (rd := .x5) (addr := al.as18Base + 104) (by omega) hpc41 dec_2224
      (by rw [hx28_41, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
      hw_v.toRead.1 hw_v.toRead.2.1 hw_v.toRead.2.2 (by decide)
    have hx5_42_val : s42.getReg .x5 = BitVec.ofNat 64 v := by
      rw [hx5_42, rdW_of_mem_eq hm41,
          hmem_s_J_ct _ (by simp only [AS18Layout.as18Base, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by rintro (h | h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega)]
      exact hv_w
    obtain ⟨s43, r43, hpc43, hm43, hx5_43, hr43⟩ := step_addi_nat_ex (regions := regions) (s := s42)
      (idx := 2225) (rd := .x5) (rs1 := .x5) (a := v) (off := 1) (by omega) hpc42 dec_2225 hx5_42_val
      (by decide) (by decide) (by decide)
    obtain ⟨s44, r44, hpc44, hwr44, hfr44, hr44⟩ := step_sd_ex (regions := regions) (s := s43)
      (idx := 2226) (addr := al.as18Base + 104) (by omega) hpc43 dec_2226
      (by rw [hr43 .x28 (by decide), hr42 .x28 (by decide), hx28_41,
              show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
      hw_v.1 hw_v.2.1 hw_v.2.2
    obtain ⟨s45, r45, hpc45, hm45, hr45⟩ := step_j_ex (regions := regions) (s := s44)
      (idx := 2227) (target := 2162) (off := (2096892 : BitVec 21)) (by omega) hpc44 dec_2227
      (pc_jal_bwd (idx := 2227) (off := 2096892) (target := 2162) (by decide) (by decide) (by omega) (by omega))
    have hmem_s_45 : MemExcept s s45 (KlVMod al) := by
      intro a ha hnot
      rw [rdW_of_mem_eq hm45,
          hfr44 a ha (fun heq => hnot (Or.inl (by subst heq; rfl))),
          rdW_of_mem_eq (hm43.trans (hm42.trans hm41)),
          hmem_s_J_ct a ha (fun h => hnot (Or.inr h))]
    have hregs45 : FPRegs al.bl.lay s45 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr45 r).trans ((hr44 r).trans ((hr43 r hnr).trans (hr42 r hnr)))) hregs41
    have hctr_45 : getS s45 al.centerAddr FP_L_W = ctr0 - cur hv_fin * MU (pos + v) (pos + u) := by
      rw [getS_of_mem_eq hm45,
          getS_of_rdW_eq (fun j hj => hfr44 _
            (by unfold AS18Layout.centerAddr AS18Layout.as18Base OFF_AS18_CENTER FP_L_W AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
            (by unfold AS18Layout.centerAddr OFF_AS18_CENTER; omega)),
          getS_of_mem_eq (hm43.trans (hm42.trans hm41)), hctrJ]
    obtain ⟨sf, rf, hpcf, hregsf, hx28f, hmemf, hctrf⟩ := ih (v + 1) s45 (ctr0 - cur hv_fin * MU (pos + v) (pos + u))
      (by omega) (by omega) hctr_next_abs hpc45 hregs45
      (by rw [hmem_s_45 _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_POS, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega)]; exact hpos)
      (by rw [hmem_s_45 _ (by simp only [AS18Layout.as18Base, OFF_AS18_M, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_M, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega)]; exact hm_w)
      (by rw [hmem_s_45 _ (by simp only [AS18Layout.as18Base, OFF_AS18_U, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_U, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega)]; exact hu_w)
      (by rw [rdW_of_mem_eq hm45]; exact hwr44.trans hx5_43)
      (fun w hw => by
        rw [hmem_s_45 _ (by simp only [AS18Layout.curVecAddr, AS18Layout.as18Base, OFF_AS18_CUR_VEC, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.curVecAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_CUR_VEC, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega)]
        exact hcur w hw)
      (fun w hw => by
        have hmu_end := kl_muAddr_end_le_sbEnd al.bl.lay (a := pos + w.val) (b := pos + u) (by omega) (by omega)
        rw [getS_of_rdW_eq (fun j hj => hmem_s_45 _
          (by simp only [AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, FP_L_MU, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hmu_end hj ⊢; omega)
          (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1, FP_L_MU] at h hmu_end hj ⊢ <;> omega))]
        exact hMU w hw)
      hctr_45
    have hr_tail := ((((r41.thenDo (GuardedRunsLe.of_exact r42)).thenDo (GuardedRunsLe.of_exact r43)).thenDo
      (GuardedRunsLe.of_exact r44)).thenDo (GuardedRunsLe.of_exact r45))
    refine ⟨sf, (((hr_1_25.thenDo rJ).thenDo hr_tail).thenDo rf).mono (by omega) (by omega),
      hpcf, hregsf, hx28f, hmem_s_45.trans hmemf, ?_⟩
    rw [hctrf]
    have hsum_split : (∑ w : Fin m, if v ≤ w.val then cur w * MU (pos + w.val) (pos + u) else 0) =
        cur hv_fin * MU (pos + v) (pos + u) +
        ∑ w : Fin m, if v + 1 ≤ w.val then cur w * MU (pos + w.val) (pos + u) else 0 := by
      have h1 : ∀ w : Fin m, (if v ≤ w.val then cur w * MU (pos + w.val) (pos + u) else 0) =
          (if w = hv_fin then cur hv_fin * MU (pos + v) (pos + u) else 0) +
          (if v + 1 ≤ w.val then cur w * MU (pos + w.val) (pos + u) else 0) := fun w => by
        by_cases heq : w = hv_fin
        · subst heq; simp [hv_fin]
        · have hne : w.val ≠ v := fun h => heq (Fin.ext h)
          by_cases hle : v ≤ w.val
          · have hle1 : v + 1 ≤ w.val := by omega
            simp [heq, hle, hle1]
          · have hle1 : ¬ (v + 1 ≤ w.val) := by omega
            simp [heq, hle, hle1]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum_split]; ring

-- =====================================================================
-- 4. Pre-`sample_1d` Deterministic Segment (`2150..2274`)
-- =====================================================================

/-- Deterministic pre-`sample_1d` segment (`2150..2274`) for coordinate `u < m`:
zeroes `CENTER`, runs `kl_v_loop`, splits `c0 = center[6]` and `f = center[5]` into
`expBuf[30..31]`, computes `pi_over_sig2 = (D[pos+u] * pi_over_s2) >> 384` into `expBuf[32..35]`,
sets `x10 = 15, x11 = 3500`, and jumps to `lbl_as18_sample_1d` (`2036`) with `x1 = 4096 + 4 * 2275`. -/
private theorem kl_u_pre_det {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {D : Nat → Int} {MU : Nat → Nat → Int} {pi_over_s2 pos m u : Nat} {cur : Fin m → Int}
    (hk1 : 1 ≤ k) (hstop : pos + m ≤ k) (hm : m ≤ AS18_BETA) (hu : u < m)
    (hD_nn : 0 ≤ D (pos + u)) (hD_lt : D (pos + u) < (2 : Int) ^ (64 * FP_L_W - 1))
    (hMU_abs : ∀ a b, a < k → b < a → |MU a b| ≤ (2 : Int) ^ FP_P)
    (hcur_abs : ∀ w : Fin m, u < w.val → |cur w| ≤ (2 : Int) ^ 17 * (2 : Int) ^ (m - 1 - w.val))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2150))
    (hregs : FPRegs al.bl.lay s)
    (hpos : rdW s (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos)
    (hm_w : rdW s (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 m)
    (hu_w : rdW s (al.as18Base + OFF_AS18_U) = BitVec.ofNat 64 u)
    (hpi : getU s al.piOverS2Addr 4 = pi_over_s2)
    (hcur : ∀ w : Fin m, u < w.val → rdW s (al.curVecAddr w.val) = BitVec.ofInt 64 (cur w))
    (hD : getS s (al.bl.lay.dAddr (pos + u)) FP_L_W = D (pos + u))
    (hMU : ∀ w : Fin m, u < w.val → getS s (al.bl.lay.muAddr (pos + w.val) (pos + u)) FP_L_MU = MU (pos + w.val) (pos + u)) :
    let ctr := kleinCenterInt MU pos m u cur
    ∃ sf : State, GuardedRunsLe regions s sf (5500 + m * 800) (5500 + m * 800) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_as18_sample_1d) ∧
      sf.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 2275) ∧
      FPRegs al.bl.lay sf ∧
      sf.getReg .x10 = BitVec.ofNat 64 AS18_KLEIN_B ∧
      sf.getReg .x11 = BitVec.ofNat 64 AS18_KLEIN_R ∧
      MemExcept s sf (KlMod al) ∧
      rdW sf (al.as18Base + OFF_AS18_U) = BitVec.ofNat 64 u ∧
      rdW sf (al.as18Base + OFF_AS18_RA_SUB) = rdW s (al.as18Base + OFF_AS18_RA_SUB) ∧
      (∀ w : Fin m, u < w.val → rdW sf (al.curVecAddr w.val) = BitVec.ofInt 64 (cur w)) ∧
      rdW sf (al.expBufAddr 30) = BitVec.ofInt 64 (kleinC0 ctr) ∧
      rdW sf (al.expBufAddr 31) = BitVec.ofNat 64 (kleinF ctr) ∧
      getU sf (al.expBufAddr 32) 4 = kleinPiOverSig2 D pi_over_s2 pos u ∧
      kleinF ctr < 2 ^ 64 ∧
      |kleinC0 ctr| ≤ (2 : Int) ^ 62 := by
  intro ctr
  have hkN := al.bl.lay.hkN
  have hlt_as18 := al.has18_lt
  have hsb_le := kl_sb_le_base al
  have hw_pos := (al.hdr_word_ok (w := 7) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_u   := al.hdr_word_ok (w := 12) (by unfold AS18_HDR_WORDS; omega)
  have hw_v   := al.hdr_word_ok (w := 13) (by unfold AS18_HDR_WORDS; omega)
  have hbuf_ctr := al.center_ok
  have hbuf_t1  := al.tmp1_ok
  have hbuf_t2  := al.tmp2_ok
  have hbuf_pi  := al.piOverS2_ok
  have hw_eb30  := al.expBuf_ok (off := 30) (n := 1) (by omega)
  have hw_eb31  := al.expBuf_ok (off := 31) (n := 1) (by omega)
  have hbuf_eb32 := al.expBuf_ok (off := 32) (n := 4) (by omega)
  -- 2150..2152: as18_get_base; ld u; blt u, 0 (not taken since 0 ≤ u < m ≤ 44)
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2150) (by omega) hpc dec_2150
    (pc_jal_bwd (idx := 2150) (off := 2096252) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_as18_get_base hr1 hregs
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 2151) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc1 dec_2151
    (by rw [hx28_1, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
  have hslt_u : (BitVec.ofNat 64 u).slt 0#64 = false := by
    rw [BitVec.slt_eq_decide, bv64_toInt_ofNat (by unfold AS18_BETA at hm; omega),
        show (0#64).toInt = 0 by decide]; simp
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (regions := regions) (s := s2)
    (idx := 2152) (target := 2153) (by omega) hpc2 dec_2152
    (by dsimp only [execInstrBr]; rw [hx5_2, rdW_of_mem_eq hm1, show al.as18Base + 96 = al.as18Base + OFF_AS18_U from rfl, hu_w, getReg_x0, hslt_u, hpc2]; simp)
  have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr3 .x28).trans ((hr2 .x28 (by decide)).trans hx28_1)
  have hregs3 : FPRegs al.bl.lay s3 := FPRegs.of_sregs (fun r hr =>
    (hr3 r).trans (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs1
  -- 2153..2157: bi_zero(CENTER, 14) -> ret 2158
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_lui1_addi_add_kl (regions := regions) (s := s3)
    (idx := 2153) (imm := OFF_AS18_CENTER) (base := al.as18Base) (rd := .x10)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc3 hx28_3 dec_2153 dec_2154 dec_2155
  obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_addi_nat_ex (regions := regions) (s := s4)
    (idx := 2156) (rd := .x11) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc4 dec_2156 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regions) (s := s5)
    (idx := 2157) (rd := .x1) (off := (2088888 : BitVec 21)) (target := lbl_bi_zero) (by omega) hpc5 dec_2157
    (pc_jal_bwd (idx := 2157) (off := 2088888) (target := lbl_bi_zero) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans hm3_s))
  have hregs6 : FPRegs al.bl.lay s6 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr6 r hnr.1).trans ((hr5 r hnr.2.2).trans (hr4 r hnr.2.1))) hregs3
  obtain ⟨s7, r7, hpc7, hr7, hmem7, hctr_zero⟩ := run_bi_zero (regions := regions) (s := s6)
    (dst := al.centerAddr) (L := 14) (ret := 2158) hbuf_ctr (by decide) (by decide)
    hpc6 hx1_6
    (by rw [hr6 .x10 (by decide), hr5 .x10 (by decide), hx10_4]; rfl)
    (by rw [hr6 .x11 (by decide)]; simpa using hx11_5)
  have hregs7 : FPRegs al.bl.lay s7 := FPRegs.of_sregs (fun r hr => hr7 r (by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs6
  have hctr7_s : getS s7 al.centerAddr FP_L_W = 0 := by
    unfold getS; rw [show FP_L_W = 14 from rfl, hctr_zero]; simp
  -- 2158..2161: as18_get_base; v = u + 1; sd V
  obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := call_as18_get_base al hk1 (idx := 2158) (by omega) hpc7 dec_2158
    (pc_jal_bwd (idx := 2158) (off := 2096220) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs7
  have hregs8 := fpRegs_of_as18_get_base hr8 hregs7
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
    (idx := 2159) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc8 dec_2159
    (by rw [hx28_8, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
  have hx5_9_val : s9.getReg .x5 = BitVec.ofNat 64 u := by
    rw [hx5_9, rdW_of_mem_eq hm8,
        (MemExcept.of_memOnlyIn_range hmem7) _ (by simp only [AS18Layout.as18Base, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by simp only [InRange, AS18Layout.centerAddr, OFF_AS18_CENTER]; omega),
        rdW_of_mem_eq hm6_s]
    exact hu_w
  obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_addi_nat_ex (regions := regions) (s := s9)
    (idx := 2160) (rd := .x5) (rs1 := .x5) (a := u) (off := 1) (by omega) hpc9 dec_2160 hx5_9_val
    (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hwr11, hfr11, hr11⟩ := step_sd_ex (regions := regions) (s := s10)
    (idx := 2161) (addr := al.as18Base + 104) (by omega) hpc10 dec_2161
    (by rw [hr10 .x28 (by decide), hr9 .x28 (by decide), hx28_8,
            show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    hw_v.1 hw_v.2.1 hw_v.2.2
  have hregs11 : FPRegs al.bl.lay s11 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr11 r).trans ((hr10 r hnr).trans (hr9 r hnr))) hregs8
  have hmem_s_11 : MemExcept s s11 (KlVMod al) := by
    intro a ha hnot
    rw [hfr11 a ha (fun heq => hnot (Or.inl (by subst heq; rfl))),
        rdW_of_mem_eq (hm10.trans (hm9.trans hm8)),
        (MemExcept.of_memOnlyIn_range hmem7) a ha (fun hr => hnot (Or.inr (Or.inl hr))),
        rdW_of_mem_eq hm6_s]
  -- 2162..2227: kl_v_loop from v = u + 1 to m
  have hcur_58 : ∀ w : Fin m, u < w.val → |cur w| ≤ (2 : Int) ^ 60 := fun w hw => by
    have h1 := hcur_abs w hw
    have hexp : m - 1 - w.val ≤ 43 := by unfold AS18_BETA at hm; omega
    have h2 : (2 : Int) ^ (m - 1 - w.val) ≤ (2 : Int) ^ 43 := pow_le_pow_right₀ (by decide) hexp
    have h3 : (2 : Int) ^ 17 * (2 : Int) ^ 43 = (2 : Int) ^ 60 := two_pow_add_int_kl (by decide)
    nlinarith [two_pow_pos_int_kl 17]
  obtain ⟨s12, r12, hpc12, hregs12, hx28_12, hmem12, hctr12⟩ := kl_v_loop al hk1 hstop hm hu hMU_abs hcur_58
    (m - (u + 1)) (u + 1) s11 0 (by omega) (by omega) (by simp) hpc11 hregs11
    (by rw [hmem_s_11 _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_POS, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega)]; exact hpos)
    (by rw [hmem_s_11 _ (by simp only [AS18Layout.as18Base, OFF_AS18_M, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_M, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega)]; exact hm_w)
    (by rw [hmem_s_11 _ (by simp only [AS18Layout.as18Base, OFF_AS18_U, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_U, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega)]; exact hu_w)
    (hwr11.trans hx5_10)
    (fun w hw => by
      have hm44 : m ≤ 44 := hm
      rw [hmem_s_11 _ (by simp only [AS18Layout.curVecAddr, AS18Layout.as18Base, OFF_AS18_CUR_VEC, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
        (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.curVecAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_CUR_VEC, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega)]
      exact hcur w hw)
    (fun w hw => by
      have hmu_end := kl_muAddr_end_le_sbEnd al.bl.lay (a := pos + w.val) (b := pos + u) (by omega) (by omega)
      rw [getS_of_rdW_eq (fun j hj => hmem_s_11 _
        (by simp only [BkzLayout.bkzEnd, BkzLayout.bkzBase, FP_L_MU, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hmu_end hj ⊢; omega)
        (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1, FP_L_MU] at h hmu_end hj ⊢ <;> omega))]
      exact hMU w hw)
    (by rw [getS_of_rdW_eq (fun j hj => hfr11 _
          (by simp only [AS18Layout.centerAddr, AS18Layout.as18Base, OFF_AS18_CENTER, FP_L_W, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hj ⊢; omega)
          (by simp only [AS18Layout.centerAddr, OFF_AS18_CENTER] at hj ⊢; omega)),
        getS_of_mem_eq (hm10.trans (hm9.trans hm8)), hctr7_s])
  have hmem_s_12 : MemExcept s s12 (KlVMod al) := hmem_s_11.trans hmem12
  have hctr12_eq : getS s12 al.centerAddr 14 = ctr := by
    rw [show (14 : Nat) = FP_L_W from rfl, hctr12, zero_sub]
    rfl
  obtain ⟨hw6_12, hw5_12, hf_lt, hc0_abs⟩ := getS_split_w6_w5 hctr12_eq (by
    have h1 := kleinCenterInt_abs_le hstop hu hMU_abs hcur_abs
    have hexp : m - 1 - u ≤ 43 := by unfold AS18_BETA at hm; omega
    have h2 : (2 : Int) ^ (m - 1 - u) - 1 < (2 : Int) ^ 43 := by
      have : (2 : Int) ^ (m - 1 - u) ≤ (2 : Int) ^ 43 := pow_le_pow_right₀ (by decide) hexp
      omega
    have h3 : (2 : Int) ^ 17 * (2 : Int) ^ 43 * (2 : Int) ^ FP_P = (2 : Int) ^ 444 := by
      rw [two_pow_add_int_kl (a := 17) (b := 43) (c := 60) (by decide),
          two_pow_add_int_kl (a := 60) (b := FP_P) (c := 444) (by unfold FP_P; decide)]
    have h4 : (2 : Int) ^ 444 < (2 : Int) ^ 446 := pow_lt_pow_right₀ (by decide) (by decide)
    have h5 : (2 : Int) ^ 17 * ((2 : Int) ^ (m - 1 - u) - 1) * (2 : Int) ^ FP_P ≤ (2 : Int) ^ 444 := by
      rw [← h3]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2.le (by positivity)) (two_pow_pos_int_kl FP_P).le
    exact lt_of_le_of_lt (h1.trans h5) h4)
  clear hD_lt
  -- 2228..2234: load c0 = center[6] -> expBuf[30]; load f = center[5] -> expBuf[31]
  obtain ⟨s13, r13, hpc13, hm13, hx5_13, hr13⟩ := step_lui1_addi_add_kl (regions := regions) (s := s12)
    (idx := 2228) (imm := OFF_AS18_CENTER) (base := al.as18Base) (rd := .x5)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc12 hx28_12 dec_2228 dec_2229 dec_2230
  have hw_c6 : WordOk regions (al.centerAddr + 48) false :=
    WordOk.toRead (hbuf_ctr.word (i := 6) (by unfold FP_L_W; decide))
  have hw_c5 : WordOk regions (al.centerAddr + 40) false :=
    WordOk.toRead (hbuf_ctr.word (i := 5) (by unfold FP_L_W; decide))
  obtain ⟨s14, r14, hpc14, hm14, hx6_14, hr14⟩ := step_ld_ex (regions := regions) (s := s13)
    (idx := 2231) (rd := .x6) (addr := al.centerAddr + 48) (by omega) hpc13 dec_2231
    (by rw [hx5_13, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hw_c6.1 hw_c6.2.1 hw_c6.2.2 (by decide)
  obtain ⟨s15, r15, hpc15, hwr15, hfr15, hr15⟩ := step_sd_ex (regions := regions) (s := s14)
    (idx := 2232) (addr := al.expBufAddr 30) (by omega) hpc14 dec_2232
    (by rw [hr14 .x28 (by decide), hr13 .x28 (by decide), hx28_12,
            show (1648 : BitVec 12) = BitVec.ofNat 12 1648 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw_eb30.word (i := 0) (by decide)).1 (hw_eb30.word (i := 0) (by decide)).2.1 (hw_eb30.word (i := 0) (by decide)).2.2
  have hc0_15 : rdW s15 (al.expBufAddr 30) = BitVec.ofInt 64 (kleinC0 ctr) := by
    rw [hwr15, hx6_14, rdW_of_mem_eq hm13, hw6_12]
  obtain ⟨s16, r16, hpc16, hm16, hx6_16, hr16⟩ := step_ld_ex (regions := regions) (s := s15)
    (idx := 2233) (rd := .x6) (addr := al.centerAddr + 40) (by omega) hpc15 dec_2233
    (by rw [hr15 .x5, hr14 .x5 (by decide), hx5_13,
            show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hw_c5.1 hw_c5.2.1 hw_c5.2.2 (by decide)
  obtain ⟨s17, r17, hpc17, hwr17, hfr17, hr17⟩ := step_sd_ex (regions := regions) (s := s16)
    (idx := 2234) (addr := al.expBufAddr 31) (by omega) hpc16 dec_2234
    (by rw [hr16 .x28 (by decide), hr15 .x28, hr14 .x28 (by decide), hr13 .x28 (by decide), hx28_12,
            show (1656 : BitVec 12) = BitVec.ofNat 12 1656 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    (hw_eb31.word (i := 0) (by decide)).1 (hw_eb31.word (i := 0) (by decide)).2.1 (hw_eb31.word (i := 0) (by decide)).2.2
  have hf_17 : rdW s17 (al.expBufAddr 31) = BitVec.ofNat 64 (kleinF ctr) := by
    rw [hwr17, hx6_16, hfr15 _ (by unfold AS18Layout.centerAddr AS18Layout.as18Base OFF_AS18_CENTER AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
      (by unfold AS18Layout.centerAddr AS18Layout.expBufAddr OFF_AS18_CENTER OFF_AS18_EXP_BUF; omega),
      rdW_of_mem_eq (hm14.trans hm13), hw5_12]
  have hc0_17 : rdW s17 (al.expBufAddr 30) = BitVec.ofInt 64 (kleinC0 ctr) := by
    rw [hfr17 _ (by unfold AS18Layout.expBufAddr AS18Layout.as18Base OFF_AS18_EXP_BUF AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
      (by unfold AS18Layout.expBufAddr; omega), rdW_of_mem_eq hm16, hc0_15]
  have hx28_17 : s17.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr17 .x28).trans ((hr16 .x28 (by decide)).trans ((hr15 .x28).trans ((hr14 .x28 (by decide)).trans ((hr13 .x28 (by decide)).trans hx28_12))))
  have hregs17 : FPRegs al.bl.lay s17 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr17 r).trans ((hr16 r hnr.2).trans ((hr15 r).trans ((hr14 r hnr.2).trans (hr13 r hnr.1))))) hregs12
  have hmem_12_17 : MemExcept s12 s17 (fun a => a = al.expBufAddr 30 ∨ a = al.expBufAddr 31) := by
    intro a ha hnot
    rw [hfr17 a ha (fun h => hnot (Or.inr h)), rdW_of_mem_eq hm16,
        hfr15 a ha (fun h => hnot (Or.inl h)), rdW_of_mem_eq (hm14.trans hm13)]
  -- 2235..2239: bi_zero(TMP1, 14) -> ret 2240
  obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_lui1_addi_add_kl (regions := regions) (s := s17)
    (idx := 2235) (imm := OFF_AS18_TMP1) (base := al.as18Base) (rd := .x10)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc17 hx28_17 dec_2235 dec_2236 dec_2237
  obtain ⟨s19, r19, hpc19, hm19, hx11_19, hr19⟩ := step_addi_nat_ex (regions := regions) (s := s18)
    (idx := 2238) (rd := .x11) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc18 dec_2238 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx1_20, hr20⟩ := step_jal_ex (regions := regions) (s := s19)
    (idx := 2239) (rd := .x1) (off := (2088560 : BitVec 21)) (target := lbl_bi_zero) (by omega) hpc19 dec_2239
    (pc_jal_bwd (idx := 2239) (off := 2088560) (target := lbl_bi_zero) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm20_17 : s20.mem = s17.mem := hm20.trans (hm19.trans hm18)
  have hregs20 : FPRegs al.bl.lay s20 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr20 r hnr.1).trans ((hr19 r hnr.2.2).trans (hr18 r hnr.2.1))) hregs17
  obtain ⟨s21, r21, hpc21, hr21, hmem21, htmp1_z21⟩ := run_bi_zero (regions := regions) (s := s20)
    (dst := al.tmp1Addr) (L := 14) (ret := 2240) hbuf_t1 (by decide) (by decide)
    hpc20 hx1_20
    (by rw [hr20 .x10 (by decide), hr19 .x10 (by decide), hx10_18]; rfl)
    (by rw [hr20 .x11 (by decide)]; simpa using hx11_19)
  have hregs21 : FPRegs al.bl.lay s21 := FPRegs.of_sregs (fun r hr => hr21 r (by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs20
  -- 2240..2247: as18_get_base; bi_copy(TMP1, PI_OVER_S2, 4) -> ret 2248
  obtain ⟨s22, r22, hpc22, hm22, hx28_22, hr22⟩ := call_as18_get_base al hk1 (idx := 2240) (by omega) hpc21 dec_2240
    (pc_jal_bwd (idx := 2240) (off := 2095892) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs21
  have hregs22 := fpRegs_of_as18_get_base hr22 hregs21
  obtain ⟨s23, r23, hpc23, hm23, hx10_23, hr23⟩ := step_lui1_addi_add_kl (regions := regions) (s := s22)
    (idx := 2241) (imm := OFF_AS18_TMP1) (base := al.as18Base) (rd := .x10)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc22 hx28_22 dec_2241 dec_2242 dec_2243
  obtain ⟨s24, r24, hpc24, hm24, hx11_24, hr24⟩ := step_addi_nat_ex (regions := regions) (s := s23)
    (idx := 2244) (rd := .x11) (rs1 := .x0) (a := 0) (off := 1920) (by omega) hpc23 dec_2244 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s25, r25, hpc25, hm25, hx11_25, hr25⟩ := step_add_bv_ex (regions := regions) (s := s24)
    (idx := 2245) (rd := .x11) (rs1 := .x28) (rs2 := .x11) (by omega) hpc24 dec_2245 (by decide)
  have hx11_25_val : s25.getReg .x11 = BitVec.ofNat 64 al.piOverS2Addr := by
    have h24 : s24.getReg .x11 = BitVec.ofNat 64 1920 := by simpa using hx11_24
    rw [hx11_25, hr24 .x28 (by decide), hr23 .x28 (by decide), hx28_22, h24, ← BitVec.ofNat_add]; rfl
  obtain ⟨s26, r26, hpc26, hm26, hx12_26, hr26⟩ := step_addi_nat_ex (regions := regions) (s := s25)
    (idx := 2246) (rd := .x12) (rs1 := .x0) (a := 0) (off := 4) (by omega) hpc25 dec_2246 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s27, r27, hpc27, hm27, hx1_27, hr27⟩ := step_jal_ex (regions := regions) (s := s26)
    (idx := 2247) (rd := .x1) (off := (2088560 : BitVec 21)) (target := lbl_bi_copy) (by omega) hpc26 dec_2247
    (pc_jal_bwd (idx := 2247) (off := 2088560) (target := lbl_bi_copy) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm27_21 : s27.mem = s21.mem := hm27.trans (hm26.trans (hm25.trans (hm24.trans (hm23.trans hm22))))
  have hregs27 : FPRegs al.bl.lay s27 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr27 r hnr.1).trans ((hr26 r hnr.2.2.2).trans ((hr25 r hnr.2.2.1).trans ((hr24 r hnr.2.2.1).trans (hr23 r hnr.2.1))))) hregs22
  obtain ⟨s28, r28, hpc28, hr28, hmem28, hcp28⟩ := run_bi_copy_words (regions := regions) (s := s27)
    (dst := al.tmp1Addr) (src := al.piOverS2Addr) (L := 4) (ret := 2248)
    (hbuf_t1.sub (off := 0) (n := 4) (by decide)) hbuf_pi.toRead
    (Or.inr (Or.inr (by simp only [AS18Layout.piOverS2Addr, AS18Layout.tmp1Addr, OFF_AS18_PI_OVER_S2, OFF_AS18_TMP1]; omega)))
    (by decide) (by decide)
    hpc27 hx1_27
    (by rw [hr27 .x10 (by decide), hr26 .x10 (by decide), hr25 .x10 (by decide), hr24 .x10 (by decide), hx10_23]; rfl)
    (by rw [hr27 .x11 (by decide), hr26 .x11 (by decide), hx11_25_val])
    (by rw [hr27 .x12 (by decide)]; simpa using hx12_26)
  have hregs28 : FPRegs al.bl.lay s28 := FPRegs.of_sregs (fun r hr => hr28 r (by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs27
  -- TMP1[0..13] holds pi_over_s2 (words 0..3 = pi_over_s2, words 4..13 = 0)!
  have htmp1_pi : getU s28 al.tmp1Addr 14 = pi_over_s2 := by
    have hsp := getU_split s28 al.tmp1Addr 4 10
    rw [show 4 + 10 = 14 from rfl] at hsp
    have hhi0 : getU s28 (al.tmp1Addr + 8 * 4) 10 = 0 := by
      have hsp21 := getU_split s21 al.tmp1Addr 4 10
      rw [show 4 + 10 = 14 from rfl, htmp1_z21] at hsp21
      have hhi21 : getU s21 (al.tmp1Addr + 8 * 4) 10 = 0 := by
        have := Nat.eq_zero_of_add_eq_zero hsp21.symm
        exact (Nat.mul_eq_zero.mp this.2).resolve_left (Nat.two_pow_pos _).ne'
      rw [getU_of_rdW_eq (fun j hj => (MemExcept.of_memOnlyIn_range hmem28) _
        (by simp only [AS18Layout.tmp1Addr, AS18Layout.as18Base, OFF_AS18_TMP1, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hj ⊢; omega)
        (by simp only [InRange, AS18Layout.tmp1Addr] at hj ⊢; omega)), getU_of_mem_eq hm27_21, hhi21]
    have hlo_pi : getU s28 al.tmp1Addr 4 = pi_over_s2 := by
      have hcp_u : getU s28 al.tmp1Addr 4 = getU s27 al.piOverS2Addr 4 := by
        unfold getU; exact Finset.sum_congr rfl fun j hj => by rw [hcp28 j (Finset.mem_range.mp hj)]
      rw [hcp_u, getU_of_mem_eq hm27_21,
          getU_of_rdW_eq (fun j hj => (MemExcept.of_memOnlyIn_range hmem21) _
            (by simp only [AS18Layout.piOverS2Addr, AS18Layout.as18Base, OFF_AS18_PI_OVER_S2, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hj ⊢; omega)
            (by simp only [InRange, AS18Layout.piOverS2Addr, AS18Layout.tmp1Addr, OFF_AS18_PI_OVER_S2, OFF_AS18_TMP1] at hj ⊢; omega)),
          getU_of_mem_eq hm20_17,
          getU_of_rdW_eq (fun j hj => hmem_12_17 _
            (by simp only [AS18Layout.piOverS2Addr, AS18Layout.as18Base, OFF_AS18_PI_OVER_S2, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hj ⊢; omega)
            (by rintro (h|h) <;> simp only [AS18Layout.piOverS2Addr, AS18Layout.expBufAddr, OFF_AS18_PI_OVER_S2, OFF_AS18_EXP_BUF] at h hj ⊢ <;> omega)),
          getU_of_rdW_eq (fun j hj => hmem_s_12 _
            (by simp only [AS18Layout.piOverS2Addr, AS18Layout.as18Base, OFF_AS18_PI_OVER_S2, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hj ⊢; omega)
            (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.piOverS2Addr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_PI_OVER_S2, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h hj ⊢ <;> omega)),
          hpi]
    rw [hsp, hhi0, Nat.mul_zero, add_zero, hlo_pi]
  -- 2248..2263: as18_get_base; bi_mul_u(TMP2, D[pos+u], TMP1, 14, FP_L_W) -> ret 2264
  have hmem_s_28_no_d : MemExcept s s28 (KlMod al) := by
    refine (hmem_s_12.mono fun a ha => by rcases ha with h|h|h <;> [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))]).trans ?_
    refine (hmem_12_17.mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rcases ha with rfl|rfl <;> simp only [InRange, AS18Layout.expBufAddr] <;> omega)))))).trans ?_
    refine (MemExcept.of_mem_eq hm20_17 _).trans ?_
    refine ((MemExcept.of_memOnlyIn_range hmem21).mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))).trans ?_
    refine (MemExcept.of_mem_eq hm27_21 _).trans ?_
    exact (MemExcept.of_memOnlyIn_range hmem28).mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [InRange, AS18Layout.tmp1Addr, FP_L_W] at ha ⊢; omega)))))))
  obtain ⟨s29, r29, hpc29, hm29, hx28_29, hr29⟩ := call_as18_get_base al hk1 (idx := 2248) (by omega) hpc28 dec_2248
    (pc_jal_bwd (idx := 2248) (off := 2095860) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs28
  have hregs29 := fpRegs_of_as18_get_base hr29 hregs28
  obtain ⟨s30, r30, hpc30, hm30, hx5_30, hr30⟩ := step_ld_ex (regions := regions) (s := s29)
    (idx := 2249) (rd := .x5) (addr := al.as18Base + 56) (by omega) hpc29 dec_2249
    (by rw [hx28_29, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
    hw_pos.1 hw_pos.2.1 hw_pos.2.2 (by decide)
  obtain ⟨s31, r31, hpc31, hm31, hx6_31, hr31⟩ := step_ld_ex (regions := regions) (s := s30)
    (idx := 2250) (rd := .x6) (addr := al.as18Base + 96) (by omega) hpc30 dec_2250
    (by rw [hr30 .x28 (by decide), hx28_29, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
  have hu_28 : rdW s28 (al.as18Base + OFF_AS18_U) = BitVec.ofNat 64 u := by
    rw [hmem28.rdW_eq (by simp only [AS18Layout.as18Base, OFF_AS18_U, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by simp only [AS18Layout.tmp1Addr, OFF_AS18_U, OFF_AS18_TMP1]; omega),
        rdW_of_mem_eq hm27_21,
        hmem21.rdW_eq (by simp only [AS18Layout.as18Base, OFF_AS18_U, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by simp only [AS18Layout.tmp1Addr, OFF_AS18_U, OFF_AS18_TMP1]; omega),
        rdW_of_mem_eq hm20_17,
        hmem_12_17 _ (by simp only [AS18Layout.as18Base, OFF_AS18_U, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by rintro (h|h) <;> simp only [AS18Layout.expBufAddr, OFF_AS18_U, OFF_AS18_EXP_BUF] at h <;> omega),
        hmem_s_12 _ (by simp only [AS18Layout.as18Base, OFF_AS18_U, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_U, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega),
        hu_w]
  have hpos_28 : rdW s28 (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos := by
    rw [hmem_s_28_no_d _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
      (by rintro (h|h|h|h|h|h|h|h|h) <;> simp only [InRange, AS18Layout.curVecAddr, AS18Layout.expBufAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_POS, OFF_AS18_RA_SUB, OFF_AS18_U, OFF_AS18_V, OFF_AS18_CUR_VEC, OFF_AS18_EXP_BUF, OFF_AS18_CENTER, OFF_AS18_TMP1, OFF_AS18_TMP2] at h <;> omega)]
    exact hpos
  obtain ⟨s32, r32, hpc32, hm32, hx5_32, hr32⟩ := step_add_bv_ex (regions := regions) (s := s31)
    (idx := 2251) (rd := .x5) (rs1 := .x5) (rs2 := .x6) (by omega) hpc31 dec_2251 (by decide)
  have hx5_32_val : s32.getReg .x5 = BitVec.ofNat 64 (pos + u) := by
    rw [hx5_32, hr31 .x5 (by decide), hx5_30, rdW_of_mem_eq hm29,
        show al.as18Base + 56 = al.as18Base + OFF_AS18_POS from rfl, hpos_28,
        hx6_31, rdW_of_mem_eq (hm30.trans hm29),
        show al.as18Base + 96 = al.as18Base + OFF_AS18_U from rfl, hu_28, ← BitVec.ofNat_add]
  obtain ⟨s33, r33, hpc33, hm33, hx6_33, hr33⟩ := step_addi_nat_ex (regions := regions) (s := s32)
    (idx := 2252) (rd := .x6) (rs1 := .x0) (a := 0) (off := 112) (by omega) hpc32 dec_2252 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s34, r34, hpc34, hm34, hx5_34, hr34⟩ := step_mul_nat_ex (regions := regions) (s := s33)
    (idx := 2253) (rd := .x5) (rs1 := .x5) (rs2 := .x6) (a := pos + u) (b := 112)
    (by omega) hpc33 dec_2253 ((hr33 .x5 (by decide)).trans hx5_32_val) (by simpa using hx6_33) (by decide)
  obtain ⟨s35, r35, hpc35, hm35, hx11_35, hr35⟩ := step_add_bv_ex (regions := regions) (s := s34)
    (idx := 2254) (rd := .x11) (rs1 := .x23) (rs2 := .x5) (by omega) hpc34 dec_2254 (by decide)
  have hx11_35_val : s35.getReg .x11 = BitVec.ofNat 64 (al.bl.lay.dAddr (pos + u)) := by
    have hx23_34 : s34.getReg .x23 = BitVec.ofNat 64 al.bl.lay.dBase := by
      rw [hr34 .x23 (by decide), hr33 .x23 (by decide), hr32 .x23 (by decide), hr31 .x23 (by decide), hr30 .x23 (by decide)]
      exact hregs29.hx23
    rw [hx11_35, hx23_34, hx5_34, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by simp only [FPLayout.dAddr, FP_L_W])
  have hx28_35 : s35.getReg .x28 = BitVec.ofNat 64 al.as18Base := by
    rw [hr35 .x28 (by decide), hr34 .x28 (by decide), hr33 .x28 (by decide), hr32 .x28 (by decide),
        hr31 .x28 (by decide), hr30 .x28 (by decide)]; exact hx28_29
  obtain ⟨s36, r36, hpc36, hm36, hx12_36, hr36⟩ := step_lui1_addi_add_kl (regions := regions) (s := s35)
    (idx := 2255) (imm := OFF_AS18_TMP1) (base := al.as18Base) (rd := .x12)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc35 hx28_35 dec_2255 dec_2256 dec_2257
  obtain ⟨s37, r37, hpc37, hm37, hx10_37, hr37⟩ := step_lui1_addi_add_kl (regions := regions) (s := s36)
    (idx := 2258) (imm := OFF_AS18_TMP2) (base := al.as18Base) (rd := .x10)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc36
    ((hr36 .x28 (by decide)).trans hx28_35) dec_2258 dec_2259 dec_2260
  obtain ⟨s38, r38, hpc38, hm38, hx13_38, hr38⟩ := step_addi_nat_ex (regions := regions) (s := s37)
    (idx := 2261) (rd := .x13) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc37 dec_2261 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s39, r39, hpc39, hm39, hx14_39, hr39⟩ := step_addi_imm_kl (regions := regions) (s := s38)
    (idx := 2262) (rd := .x14) (rs1 := .x9) (imm := 0) (by omega) hpc38 dec_2262 (by decide)
  obtain ⟨s40, r40, hpc40, hm40, hx1_40, hr40⟩ := step_jal_ex (regions := regions) (s := s39)
    (idx := 2263) (rd := .x1) (off := (2088996 : BitVec 21)) (target := lbl_bi_mul_u) (by omega) hpc39 dec_2263
    (pc_jal_bwd (idx := 2263) (off := 2088996) (target := lbl_bi_mul_u) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm40_28 : s40.mem = s28.mem :=
    hm40.trans (hm39.trans (hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans (hm33.trans (hm32.trans (hm31.trans (hm30.trans hm29))))))))))
  have hregs40 : FPRegs al.bl.lay s40 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr40 r hnr.1).trans ((hr39 r hnr.2.2.2.2.2.2.2).trans ((hr38 r hnr.2.2.2.2.2.2.1).trans
      ((hr37 r hnr.2.2.2.1).trans ((hr36 r hnr.2.2.2.2.2.1).trans ((hr35 r hnr.2.2.2.2.1).trans
        ((hr34 r hnr.2.1).trans ((hr33 r hnr.2.2.1).trans ((hr32 r hnr.2.1).trans
          ((hr31 r hnr.2.2.1).trans (hr30 r hnr.2.1))))))))))) hregs29
  have hd_end := kl_dAddr_end_le_sbEnd al.bl.lay (i := pos + u) (by omega)
  have hd_disj_t2 : al.bl.lay.dAddr (pos + u) + 8 * 14 ≤ al.tmp2Addr := by
    simp only [AS18Layout.tmp2Addr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, FP_L_W] at hd_end ⊢; omega
  have hd_disj_sb : al.bl.lay.sb + 256 ≤ al.bl.lay.dAddr (pos + u) := by
    simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  have hsb_le_end : al.bl.lay.sb + 256 ≤ al.bl.lay.sbEnd := by
    simp only [FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  obtain ⟨s41, r41, hpc41, hr41, hmem41, hmul41, _, _⟩ := run_bi_mul_u (regions := regions) (s := s40)
    (dst := al.tmp2Addr) (pa := al.bl.lay.dAddr (pos + u)) (pb := al.tmp1Addr) (sb := al.bl.lay.sb)
    (L := 14) (ret := 2264)
    hbuf_t2 (al.bl.lay.dAddr_ok (by omega)).toRead hbuf_t1.toRead al.bl.lay.hdr_ok
    (Or.inr hd_disj_t2)
    (Or.inr (by simp only [AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_TMP1, OFF_AS18_TMP2]; omega))
    (Or.inr (by simp only [AS18Layout.tmp2Addr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, OFF_AS18_TMP2]; omega))
    (Or.inr hd_disj_sb)
    (Or.inr (by simp only [AS18Layout.tmp1Addr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, OFF_AS18_TMP1]; omega))
    (by decide) (by decide) hpc40 hx1_40
    (by rw [hr40 .x10 (by decide), hr39 .x10 (by decide), hr38 .x10 (by decide), hx10_37]; rfl)
    (by rw [hr40 .x11 (by decide), hr39 .x11 (by decide), hr38 .x11 (by decide), hr37 .x11 (by decide), hr36 .x11 (by decide), hx11_35_val])
    (by rw [hr40 .x12 (by decide), hr39 .x12 (by decide), hr38 .x12 (by decide), hr37 .x12 (by decide), hx12_36]; rfl)
    (by rw [hr40 .x13 (by decide), hr39 .x13 (by decide)]; simpa using hx13_38)
    (by rw [hr40 .x21 (by decide), hr39 .x21 (by decide), hr38 .x21 (by decide), hr37 .x21 (by decide),
            hr36 .x21 (by decide), hr35 .x21 (by decide), hr34 .x21 (by decide), hr33 .x21 (by decide),
            hr32 .x21 (by decide), hr31 .x21 (by decide), hr30 .x21 (by decide)]; exact hregs29.hx21)
  have hregs41 : FPRegs al.bl.lay s41 := FPRegs.of_calleeSaved hr41 hregs40
  have hd_u40 : getU s40 (al.bl.lay.dAddr (pos + u)) 14 = (D (pos + u)).toNat := by
    have hd_s40 : getS s40 (al.bl.lay.dAddr (pos + u)) 14 = D (pos + u) := by
      rw [getS_of_mem_eq hm40_28,
          getS_of_rdW_eq (fun j hj => hmem_s_28_no_d _
            (by simp only [BkzLayout.bkzEnd, BkzLayout.bkzBase, FP_L_W, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hd_end hj ⊢; omega)
            (by rintro (h|h|h|h|h|h|h|h|h) <;>
                simp only [InRange, AS18Layout.curVecAddr, AS18Layout.expBufAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, OFF_AS18_RA_SUB, OFF_AS18_U, OFF_AS18_V, OFF_AS18_CUR_VEC, OFF_AS18_EXP_BUF, OFF_AS18_CENTER, OFF_AS18_TMP1, OFF_AS18_TMP2, FP_L_W] at h hd_end hd_disj_sb hj ⊢ <;> omega))]
      exact hD
    have hlt_u : getU s40 (al.bl.lay.dAddr (pos + u)) 14 < 2 ^ (64 * 14 - 1) := by
      by_contra hge
      unfold getS at hd_s40
      rw [if_neg hge] at hd_s40
      have hlt_full : (getU s40 (al.bl.lay.dAddr (pos + u)) 14 : Int) < ((2 ^ (64 * 14) : Nat) : Int) :=
        Int.ofNat_lt.mpr (getU_lt s40 (al.bl.lay.dAddr (pos + u)) 14)
      linarith only [hd_s40, hD_nn, hlt_full]
    unfold getS at hd_s40
    rw [if_pos hlt_u] at hd_s40
    exact Int.ofNat.inj (hd_s40.trans (Int.toNat_of_nonneg hD_nn).symm)
  have htmp2_41 : getU s41 al.tmp2Addr 28 = (D (pos + u)).toNat * pi_over_s2 := by
    rw [hmul41, hd_u40, getU_of_mem_eq hm40_28, htmp1_pi]
  -- 2264..2270: as18_get_base; bi_copy(expBuf[32], TMP2 + 48, 4) -> ret 2271
  obtain ⟨s42, r42, hpc42, hm42, hx28_42, hr42⟩ := call_as18_get_base al hk1 (idx := 2264) (by omega) hpc41 dec_2264
    (pc_jal_bwd (idx := 2264) (off := 2095796) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs41
  have hregs42 := fpRegs_of_as18_get_base hr42 hregs41
  obtain ⟨s43, r43, hpc43, hm43, hx10_43, hr43⟩ := step_addi_nat_ex (regions := regions) (s := s42)
    (idx := 2265) (rd := .x10) (rs1 := .x28) (a := al.as18Base) (off := 1664) (by omega) hpc42 dec_2265 hx28_42
    (by decide) (by decide) (by decide)
  obtain ⟨s44, r44, hpc44, hm44, hx11_44, hr44⟩ := step_lui1_addi_add_kl (regions := regions) (s := s43)
    (idx := 2266) (imm := 2336) (base := al.as18Base) (rd := .x11)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc43
    ((hr43 .x28 (by decide)).trans hx28_42) dec_2266 dec_2267 dec_2268
  obtain ⟨s45, r45, hpc45, hm45, hx12_45, hr45⟩ := step_addi_nat_ex (regions := regions) (s := s44)
    (idx := 2269) (rd := .x12) (rs1 := .x0) (a := 0) (off := 4) (by omega) hpc44 dec_2269 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s46, r46, hpc46, hm46, hx1_46, hr46⟩ := step_jal_ex (regions := regions) (s := s45)
    (idx := 2270) (rd := .x1) (off := (2088468 : BitVec 21)) (target := lbl_bi_copy) (by omega) hpc45 dec_2270
    (pc_jal_bwd (idx := 2270) (off := 2088468) (target := lbl_bi_copy) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm46_41 : s46.mem = s41.mem := hm46.trans (hm45.trans (hm44.trans (hm43.trans hm42)))
  have hregs46 : FPRegs al.bl.lay s46 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr46 r hnr.1).trans ((hr45 r hnr.2.2.2).trans ((hr44 r hnr.2.2.1).trans (hr43 r hnr.2.1)))) hregs42
  obtain ⟨s47, r47, hpc47, hr47, hmem47, hcp47⟩ := run_bi_copy_words (regions := regions) (s := s46)
    (dst := al.expBufAddr 32) (src := al.tmp2Addr + 48) (L := 4) (ret := 2271)
    hbuf_eb32 (by have h := hbuf_t2.sub (off := 6) (n := 4) (by decide); exact h.toRead)
    (Or.inr (Or.inl (by simp only [AS18Layout.expBufAddr, AS18Layout.tmp2Addr, OFF_AS18_EXP_BUF, OFF_AS18_TMP2]; omega)))
    (by decide) (by decide) hpc46 hx1_46
    (by rw [hr46 .x10 (by decide), hr45 .x10 (by decide), hr44 .x10 (by decide), hx10_43]; rfl)
    (by rw [hr46 .x11 (by decide), hr45 .x11 (by decide), hx11_44]
        exact congrArg (BitVec.ofNat 64) (by simp only [AS18Layout.tmp2Addr, OFF_AS18_TMP2]))
    (by rw [hr46 .x12 (by decide)]; simpa using hx12_45)
  have hregs47 : FPRegs al.bl.lay s47 := FPRegs.of_sregs (fun r hr => hr47 r (by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs46
  have hpi_sig2_47 : getU s47 (al.expBufAddr 32) 4 = kleinPiOverSig2 D pi_over_s2 pos u := by
    have hcp_u : getU s47 (al.expBufAddr 32) 4 = getU s46 (al.tmp2Addr + 48) 4 := by
      unfold getU; exact Finset.sum_congr rfl fun j hj => by rw [hcp47 j (Finset.mem_range.mp hj)]
    rw [hcp_u, getU_of_mem_eq hm46_41, getU_28_mid4_eq htmp2_41]; rfl
  -- 2271..2274: x10 = 15; x11 = 3500; JAL x1, as18_sample_1d (ret = 2275)
  obtain ⟨s48, r48, hpc48, hm48, hx10_48, hr48⟩ := step_addi_nat_ex (regions := regions) (s := s47)
    (idx := 2271) (rd := .x10) (rs1 := .x0) (a := 0) (off := 17) (by omega) hpc47 dec_2271 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s49, r49, hpc49, hm49, hx11_49, hr49⟩ := step_alu_ex (regions := regions) (s := s48)
    (idx := 2272) (rd := .x11) (val := BitVec.ofNat 64 2097152) (by omega) hpc48 dec_2272 rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rfl) (by decide)
  obtain ⟨s50, r50, hpc50, hm50, hx11_50, hr50⟩ := step_addi_imm_kl (regions := regions) (s := s49)
    (idx := 2273) (rd := .x11) (rs1 := .x11) (imm := (1 : BitVec 12)) (by omega) hpc49 dec_2273 (by decide)
  have hx11_50_val : s50.getReg .x11 = BitVec.ofNat 64 AS18_KLEIN_R := by
    rw [hx11_50, hx11_49]; decide
  obtain ⟨s51, r51, hpc51, hm51, hx1_51, hr51⟩ := step_jal_ex (regions := regions) (s := s50)
    (idx := 2274) (rd := .x1) (off := (2096200 : BitVec 21)) (target := lbl_as18_sample_1d) (by omega) hpc50 dec_2274
    (pc_jal_bwd (idx := 2274) (off := 2096200) (target := lbl_as18_sample_1d) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm51_47 : s51.mem = s47.mem := hm51.trans (hm50.trans (hm49.trans hm48))
  have hregs51 : FPRegs al.bl.lay s51 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr51 r hnr.1).trans ((hr50 r hnr.2.2).trans ((hr49 r hnr.2.2).trans (hr48 r hnr.2.1)))) hregs47
  have hmem_s_51 : MemExcept s s51 (KlMod al) := by
    refine hmem_s_28_no_d.trans ?_
    refine (MemExcept.of_mem_eq hm40_28 _).trans ?_
    refine (hmem41.mono fun a ha => ?_).trans ?_
    · rcases ha with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [InRange, AS18Layout.tmp2Addr, FP_L_W] at h ⊢; omega))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
          rcases h with rfl | h
          · simp only [InRange]; omega
          · simp only [InRange] at h ⊢; omega))))))))
    refine (MemExcept.of_mem_eq hm46_41 _).trans ?_
    exact ((MemExcept.of_memOnlyIn_range hmem47).mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [InRange, AS18Layout.expBufAddr] at ha ⊢; omega)))))).trans
      (MemExcept.of_mem_eq hm51_47 _)
  have hmem_17_51 : MemExcept s17 s51 (fun a => InRange a al.tmp1Addr (al.tmp1Addr + 8 * FP_L_W) ∨
      InRange a al.tmp2Addr (al.tmp2Addr + 8 * (2 * FP_L_W)) ∨
      (InRange a al.bl.lay.sb (al.bl.lay.sb + 256) ∧ a ≠ al.bl.lay.sb + 104 ∧ a ≠ al.bl.lay.sb + 120) ∨
      InRange a (al.expBufAddr 32) (al.expBufAddr 36)) := by
    refine (MemExcept.of_mem_eq hm20_17 _).trans (((MemExcept.of_memOnlyIn_range hmem21).mono fun a ha => Or.inl ha).trans ?_)
    refine (MemExcept.of_mem_eq hm27_21 _).trans (((MemExcept.of_memOnlyIn_range hmem28).mono fun a ha => Or.inl (by simp only [InRange, AS18Layout.tmp1Addr, FP_L_W] at ha ⊢; omega)).trans ?_)
    refine (MemExcept.of_mem_eq hm40_28 _).trans ((hmem41.mono fun a ha => by
      rcases ha with h | h
      · exact Or.inr (Or.inl (by simp only [InRange, AS18Layout.tmp2Addr, FP_L_W] at h ⊢; omega))
      · exact Or.inr (Or.inr (Or.inl (by rcases h with rfl | h <;> simp only [InRange] at * <;> omega)))).trans ?_)
    exact (MemExcept.of_mem_eq hm46_41 _).trans (((MemExcept.of_memOnlyIn_range hmem47).mono fun a ha => Or.inr (Or.inr (Or.inr (by simp only [InRange, AS18Layout.expBufAddr] at ha ⊢; omega)))).trans
      (MemExcept.of_mem_eq hm51_47 _))
  -- Combine all runs into a single GuardedRunsLe
  have hr_all : GuardedRunsLe regions s s51 (5500 + m * 800) (5500 + m * 800) := by
    have ha := ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      ((r4.thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6))).thenDo r7)
    have hb := ((((r8.thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
      (GuardedRunsLe.of_exact r11)).thenDo r12)
    have hc := ((((((((r13.thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
      (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
      ((r18.thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20))).thenDo r21).thenDo
      ((((((r22.thenDo r23).thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo
        (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo r28)))
    have hd := ((((((((((((r29.thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
      (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)).thenDo (GuardedRunsLe.of_exact r34)).thenDo
      (GuardedRunsLe.of_exact r35)).thenDo r36).thenDo r37).thenDo (GuardedRunsLe.of_exact r38)).thenDo
      (GuardedRunsLe.of_exact r39)).thenDo (GuardedRunsLe.of_exact r40)).thenDo r41)
    have r49' : GuardedRuns regions image s48 s49 1 1 := by simpa only [instructionCycles] using r49
    have he := ((((((r42.thenDo (GuardedRunsLe.of_exact r43)).thenDo r44).thenDo (GuardedRunsLe.of_exact r45)).thenDo
      (GuardedRunsLe.of_exact r46)).thenDo r47).thenDo
      ((((GuardedRunsLe.of_exact r48).thenDo (GuardedRunsLe.of_exact r49')).thenDo
        (GuardedRunsLe.of_exact r50)).thenDo (GuardedRunsLe.of_exact r51)))
    exact ((((ha.thenDo hb).thenDo hc).thenDo hd).thenDo he).mono (by omega) (by omega)
  refine ⟨s51, hr_all, hpc51, hx1_51, hregs51,
    by rw [hr51 .x10 (by decide), hr50 .x10 (by decide), hr49 .x10 (by decide), hx10_48]; rfl,
    by rw [hr51 .x11 (by decide), hx11_50_val],
    hmem_s_51, ?_, ?_, ?_, ?_, ?_, ?_, hf_lt, hc0_abs⟩
  · rw [hmem_17_51 _ (by simp only [AS18Layout.as18Base, OFF_AS18_U, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
      (by rintro (h|h|h|h) <;> simp only [InRange, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, AS18Layout.expBufAddr, OFF_AS18_U, OFF_AS18_TMP1, OFF_AS18_TMP2, OFF_AS18_EXP_BUF] at h <;> omega),
      hmem_12_17 _ (by simp only [AS18Layout.as18Base, OFF_AS18_U, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
        (by rintro (h|h) <;> simp only [AS18Layout.expBufAddr, OFF_AS18_U, OFF_AS18_EXP_BUF] at h <;> omega),
      hmem_s_12 _ (by simp only [AS18Layout.as18Base, OFF_AS18_U, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
        (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_U, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega),
      hu_w]
  · rw [hmem_17_51 _ (by simp only [AS18Layout.as18Base, OFF_AS18_RA_SUB, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
      (by rintro (h|h|h|h) <;> simp only [InRange, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, AS18Layout.expBufAddr, OFF_AS18_RA_SUB, OFF_AS18_TMP1, OFF_AS18_TMP2, OFF_AS18_EXP_BUF] at h <;> omega),
      hmem_12_17 _ (by simp only [AS18Layout.as18Base, OFF_AS18_RA_SUB, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
        (by rintro (h|h) <;> simp only [AS18Layout.expBufAddr, OFF_AS18_RA_SUB, OFF_AS18_EXP_BUF] at h <;> omega),
      hmem_s_12 _ (by simp only [AS18Layout.as18Base, OFF_AS18_RA_SUB, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
        (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_RA_SUB, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega)]
  · intro w hw
    have hm44 : m ≤ 44 := hm
    rw [hmem_17_51 _ (by simp only [AS18Layout.curVecAddr, AS18Layout.as18Base, OFF_AS18_CUR_VEC, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
      (by rintro (h|h|h|h) <;> simp only [InRange, AS18Layout.curVecAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, AS18Layout.expBufAddr, OFF_AS18_CUR_VEC, OFF_AS18_TMP1, OFF_AS18_TMP2, OFF_AS18_EXP_BUF] at h <;> omega),
      hmem_12_17 _ (by simp only [AS18Layout.curVecAddr, AS18Layout.as18Base, OFF_AS18_CUR_VEC, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
        (by rintro (h|h) <;> simp only [AS18Layout.curVecAddr, AS18Layout.expBufAddr, OFF_AS18_CUR_VEC, OFF_AS18_EXP_BUF] at h <;> omega),
      hmem_s_12 _ (by simp only [AS18Layout.curVecAddr, AS18Layout.as18Base, OFF_AS18_CUR_VEC, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
        (by rintro (h|h|h) <;> simp only [InRange, AS18Layout.curVecAddr, AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_CUR_VEC, OFF_AS18_V, OFF_AS18_CENTER, OFF_AS18_TMP1] at h <;> omega)]
    exact hcur w hw
  · rw [hmem_17_51 _ (by simp only [AS18Layout.expBufAddr, AS18Layout.as18Base, OFF_AS18_EXP_BUF, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
      (by rintro (h|h|h|h) <;> simp only [InRange, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, AS18Layout.expBufAddr, OFF_AS18_TMP1, OFF_AS18_TMP2, OFF_AS18_EXP_BUF] at h <;> omega),
      hc0_17]
  · rw [hmem_17_51 _ (by simp only [AS18Layout.expBufAddr, AS18Layout.as18Base, OFF_AS18_EXP_BUF, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
      (by rintro (h|h|h|h) <;> simp only [InRange, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, AS18Layout.expBufAddr, OFF_AS18_TMP1, OFF_AS18_TMP2, OFF_AS18_EXP_BUF] at h <;> omega),
      hf_17]
  · rw [getU_of_mem_eq hm51_47, hpi_sig2_47]

-- =====================================================================
-- 5. Outer `u`-Loop (`2150..2284`) & Main Theorem `run_as18_klein_sample`
-- =====================================================================

/-- Randomized `RandSpec` certification of the `kl_u_lp` loop (`2150..2284`)
for `rem` remaining coordinates (`u = rem - 1` down to `0`, exiting when `u = -1`). -/
private theorem kl_u_loop_rand {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {D : Nat → Int} {MU : Nat → Nat → Int} {pi_over_s2 pos m ret : Nat}
    (hk1 : 1 ≤ k) (hstop : pos + m ≤ k) (hm : m ≤ AS18_BETA)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hD_nn : ∀ u < m, 0 ≤ D (pos + u))
    (hD_lt : ∀ u < m, D (pos + u) < (2 : Int) ^ (64 * FP_L_W - 1))
    (hMU_abs : ∀ a b, a < k → b < a → |MU a b| ≤ (2 : Int) ^ FP_P) :
    ∀ (rem : Nat) (s : State) (cur : Fin m → Int),
      rem ≤ m →
      (∀ w : Fin m, rem ≤ w.val → |cur w| ≤ (2 : Int) ^ 17 * (2 : Int) ^ (m - 1 - w.val)) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 2150) →
      FPRegs al.bl.lay s →
      rdW s (al.as18Base + OFF_AS18_RA_SUB) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos →
      rdW s (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 m →
      rdW s (al.as18Base + OFF_AS18_U) = BitVec.ofInt 64 ((rem : Int) - 1) →
      getU s al.piOverS2Addr 4 = pi_over_s2 →
      (∀ w : Fin m, rem ≤ w.val → rdW s (al.curVecAddr w.val) = BitVec.ofInt 64 (cur w)) →
      (∀ u < m, getS s (al.bl.lay.dAddr (pos + u)) FP_L_W = D (pos + u)) →
      (∀ a b, a < k → b < a → getS s (al.bl.lay.muAddr a b) FP_L_MU = MU a b) →
      RandSpec regions s (30 + rem * cyKleinStep m) (30 + rem * cyKleinStep m)
        (rv64KleinLoop D MU pi_over_s2 pos m rem cur)
        (fun x sf =>
          sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
          FPRegs al.bl.lay sf ∧
          MemExcept s sf (KlMod al) ∧
          (∀ w : Fin m, rdW sf (al.curVecAddr w.val) = BitVec.ofInt 64 (x w)) ∧
          (∀ w : Fin m, |x w| ≤ (2 : Int) ^ 17 * (2 : Int) ^ (m - 1 - w.val))) := by
  have hlt_as18 := al.has18_lt
  have hsb_le := kl_sb_le_base al
  have hw_ra := (al.hdr_word_ok (w := 1) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_u  := al.hdr_word_ok (w := 12) (by unfold AS18_HDR_WORDS; omega)
  intro rem
  induction rem with
  | zero =>
    intro s cur _ hcur_abs hpc hregs hra _ _ hu_w _ hcur _ _
    -- 2150..2152 -> 2283..2284: u = -1 < 0, branch to kl_done, load RA_SUB, ret!
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2150) (by omega) hpc dec_2150
      (pc_jal_bwd (idx := 2150) (off := 2096252) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2151) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc1 dec_2151
      (by rw [hx28_1, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
    have hslt_neg : (BitVec.ofInt 64 (-1)).slt 0#64 = true := by decide
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (regions := regions) (s := s2)
      (idx := 2152) (target := 2283) (by omega) hpc2 dec_2152
      (by dsimp only [execInstrBr]
          rw [hx5_2, rdW_of_mem_eq hm1, show al.as18Base + 96 = al.as18Base + OFF_AS18_U from rfl, hu_w,
              show ((0 : Nat) : Int) - 1 = -1 from rfl, getReg_x0, hslt_neg, hpc2]
          simp [pc_branch_fwd (idx := 2152) (off := 524) (target := 2283) (by decide) (by omega)])
    obtain ⟨s4, r4, hpc4, hm4, hx1_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 2283) (rd := .x1) (addr := al.as18Base + 8) (by omega) hpc3 dec_2283
      (by rw [hr3 .x28, hr2 .x28 (by decide), hx28_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hw_ra.1 hw_ra.2.1 hw_ra.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_ret_ex (regions := regions) (s := s4)
      (idx := 2284) (target := ret) (by omega) hpc4 dec_2284
      (by rw [hx1_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), show al.as18Base + 8 = al.as18Base + OFF_AS18_RA_SUB from rfl, hra]) hret
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hr_all : GuardedRunsLe regions s s5 30 30 :=
      ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega)
    exact (hr_all.toRandSpec.map (fun _ => cur)).weaken (by simp) (by simp) (fun x sf ⟨_, hx, hsf⟩ => by
      subst hx; subst hsf
      exact ⟨hpc5,
        FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x1 ∧ r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hr5 r).trans ((hr4 r hnr.1).trans ((hr3 r).trans (hr2 r hnr.2)))) hregs1,
        MemExcept.of_mem_eq hm5_s _,
        fun w => by rw [rdW_of_mem_eq hm5_s]; exact hcur w (Nat.zero_le _),
        fun w => hcur_abs w (Nat.zero_le _)⟩)
  | succ rem ih =>
    intro s cur hrem_le hcur_abs hpc hregs hra hpos hm_w hu_w hpi hcur hD hMU
    have hu_lt : rem < m := by omega
    have hu_w_nat : rdW s (al.as18Base + OFF_AS18_U) = BitVec.ofNat 64 rem := by
      rw [hu_w, show (((rem + 1 : Nat) : Int) - 1) = (rem : Int) by omega, BitVec.ofInt_natCast]
    -- Step 1: kl_u_pre_det (2150..2274)
    obtain ⟨s1, r1, hpc1, hx1_1, hregs1, hx10_1, hx11_1, hmem1, hu1, hra1, hcur1, hc0_1, hf_1, hpi1, hf_lt, hc0_abs⟩ :=
      kl_u_pre_det al hk1 hstop hm hu_lt (hD_nn rem hu_lt) (hD_lt rem hu_lt) hMU_abs
        (fun w hw => hcur_abs w (by omega)) hpc hregs hpos hm_w hu_w_nat hpi
        (fun w hw => hcur w (by omega)) (hD rem hu_lt) (fun w hw => hMU (pos + w.val) (pos + rem) (by omega) (by omega))
    -- Step 2: run_as18_sample_1d (2036..2144, ret = 2275)
    set ctr := kleinCenterInt MU pos m rem cur
    have hc0_toInt : (BitVec.ofInt 64 (kleinC0 ctr)).toInt = kleinC0 ctr :=
      bv64_toInt_ofInt_kl (by have := (abs_le.mp hc0_abs).1; omega)
        (by have := (abs_le.mp hc0_abs).2; omega)
    have h1d := run_as18_sample_1d al (s := s1) (B := AS18_KLEIN_B) (R := AS18_KLEIN_R)
      (f := kleinF ctr) (pi_over_sig2 := kleinPiOverSig2 D pi_over_s2 pos rem) (ret := 2275)
      (c0 := BitVec.ofInt 64 (kleinC0 ctr)) hk1 (by decide) (by decide) (by decide) hf_lt (by omega)
      hpc1 hx1_1 hregs1 hx10_1 hx11_1 hc0_1 hf_1 hpi1
    rw [hc0_toInt] at h1d
    -- Step 3: post-1d store cur_vec[rem] = z, U = rem - 1, J 2150 (2275..2282)
    have hpost : ∀ (z : Int) (s2 : State),
        (s2.pc = BitVec.ofNat 64 (4096 + 4 * 2275) ∧
         FPRegs al.bl.lay s2 ∧
         MemExcept s1 s2 (S1dMod al) ∧
         s2.getReg .x10 = BitVec.ofInt 64 z ∧
         |z - kleinC0 ctr| ≤ (2 : Int) ^ (AS18_KLEIN_B - 1)) →
        ∃ s3 : State, GuardedRunsLe regions s2 s3 30 30 ∧
          s3.pc = BitVec.ofNat 64 (4096 + 4 * 2150) ∧
          FPRegs al.bl.lay s3 ∧
          MemExcept s s3 (KlMod al) ∧
          rdW s3 (al.as18Base + OFF_AS18_RA_SUB) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
          rdW s3 (al.as18Base + OFF_AS18_U) = BitVec.ofInt 64 ((rem : Int) - 1) ∧
          (∀ w : Fin m, rem ≤ w.val →
            rdW s3 (al.curVecAddr w.val) = BitVec.ofInt 64 (if w.val = rem then z else cur w)) ∧
          (∀ w : Fin m, rem ≤ w.val →
            |(if w.val = rem then z else cur w)| ≤ (2 : Int) ^ 17 * (2 : Int) ^ (m - 1 - w.val)) := by
      intro z s2 ⟨hpc2, hregs2, hmem2, hx10_2, hz_diff⟩
      obtain ⟨s2a, r2a, hpc2a, hm2a, hx28_2a, hr2a⟩ := call_as18_get_base al hk1 (idx := 2275) (by omega) hpc2 dec_2275
        (pc_jal_bwd (idx := 2275) (off := 2095752) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs2
      have hregs2a := fpRegs_of_as18_get_base hr2a hregs2
      obtain ⟨s2b, r2b, hpc2b, hm2b, hx5_2b, hr2b⟩ := step_ld_ex (regions := regions) (s := s2a)
        (idx := 2276) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc2a dec_2276
        (by rw [hx28_2a, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
        hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
      have hu2 : rdW s2 (al.as18Base + OFF_AS18_U) = BitVec.ofNat 64 rem := by
        rw [hmem2 _ (by unfold AS18Layout.as18Base OFF_AS18_U AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
          (by rintro (h|h) <;> simp only [InRange, AS18Layout.expBufAddr, OFF_AS18_U, OFF_AS18_EXP_BUF] at h <;> omega), hu1]
      have hx5_2b_val : s2b.getReg .x5 = BitVec.ofNat 64 rem := by
        rw [hx5_2b, rdW_of_mem_eq hm2a, show al.as18Base + 96 = al.as18Base + OFF_AS18_U from rfl, hu2]
      obtain ⟨s2c, r2c, hpc2c, hm2c, hx6_2c, hr2c⟩ := step_slli_nat_ex (regions := regions) (s := s2b)
        (idx := 2277) (rd := .x6) (rs1 := .x5) (a := rem) (sh := 3) (by omega) hpc2b dec_2277 hx5_2b_val
        (by decide) (by decide)
      obtain ⟨s2d, r2d, hpc2d, hm2d, hx6_2d, hr2d⟩ := step_add_bv_ex (regions := regions) (s := s2c)
        (idx := 2278) (rd := .x6) (rs1 := .x28) (rs2 := .x6) (by omega) hpc2c dec_2278 (by decide)
      have hx6_2d_val : s2d.getReg .x6 = BitVec.ofNat 64 (al.as18Base + 8 * rem) := by
        rw [hx6_2d, hr2c .x28 (by decide), hr2b .x28 (by decide), hx28_2a, hx6_2c,
            ← BitVec.ofNat_add, show rem * 2 ^ 3 = 8 * rem by ring]
      have hw_cv := al.curVec_word_ok (u := rem) (by omega)
      obtain ⟨s2e, r2e, hpc2e, hwr2e, hfr2e, hr2e⟩ := step_sd_ex (regions := regions) (s := s2d)
        (idx := 2279) (addr := al.curVecAddr rem) (by omega) hpc2d dec_2279
        (by rw [hx6_2d_val, show (256 : BitVec 12) = BitVec.ofNat 12 256 from rfl, bv64_add_sext12_nat (by decide)]
            unfold AS18Layout.curVecAddr OFF_AS18_CUR_VEC; congr 1; omega)
        hw_cv.1 hw_cv.2.1 hw_cv.2.2
      have hcv_2e : rdW s2e (al.curVecAddr rem) = BitVec.ofInt 64 z := by
        rw [hwr2e, hr2d .x10 (by decide), hr2c .x10 (by decide), hr2b .x10 (by decide),
            hr2a .x10 (by decide) (by decide) (by decide), hx10_2]
      obtain ⟨s2f, r2f, hpc2f, hm2f, hx5_2f, hr2f⟩ := step_addi_imm_kl (regions := regions) (s := s2e)
        (idx := 2280) (rd := .x5) (rs1 := .x5) (imm := (4095 : BitVec 12)) (by omega) hpc2e dec_2280 (by decide)
      have hx5_2f_val : s2f.getReg .x5 = BitVec.ofInt 64 ((rem : Int) - 1) := by
        rw [hx5_2f, hr2e .x5, hr2d .x5 (by decide), hr2c .x5 (by decide), hx5_2b_val,
            show signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) by decide,
            ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]; rfl
      obtain ⟨s2g, r2g, hpc2g, hwr2g, hfr2g, hr2g⟩ := step_sd_ex (regions := regions) (s := s2f)
        (idx := 2281) (addr := al.as18Base + 96) (by omega) hpc2f dec_2281
        (by rw [hr2f .x28 (by decide), hr2e .x28, hr2d .x28 (by decide), hr2c .x28 (by decide),
                hr2b .x28 (by decide), hx28_2a, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl,
                bv64_add_sext12_nat (by decide)])
        hw_u.1 hw_u.2.1 hw_u.2.2
      obtain ⟨s2h, r2h, hpc2h, hm2h, hr2h⟩ := step_j_ex (regions := regions) (s := s2g)
        (idx := 2282) (target := 2150) (off := (2096624 : BitVec 21)) (by omega) hpc2g dec_2282
        (pc_jal_bwd (idx := 2282) (off := 2096624) (target := 2150) (by decide) (by decide) (by omega) (by omega))
      have hmem_s_2h : MemExcept s s2h (KlMod al) := by
        have hmem_2_2h : MemExcept s2 s2h (KlMod al) := fun a ha hnot => by
          rw [rdW_of_mem_eq hm2h, hfr2g a ha (fun h => hnot (Or.inr (Or.inl (by subst h; rfl)))),
              rdW_of_mem_eq hm2f,
              hfr2e a ha (fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl (by subst h; unfold InRange AS18Layout.curVecAddr; omega)))))),
              rdW_of_mem_eq (hm2d.trans (hm2c.trans (hm2b.trans hm2a)))]
        refine hmem1.trans ((hmem2.mono fun a ha => ?_).trans hmem_2_2h)
        rcases ha with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      have hr_2_2h : GuardedRunsLe regions s2 s2h 30 30 :=
        (((((((r2a.thenDo (GuardedRunsLe.of_exact r2b)).thenDo (GuardedRunsLe.of_exact r2c)).thenDo
          (GuardedRunsLe.of_exact r2d)).thenDo (GuardedRunsLe.of_exact r2e)).thenDo
          (GuardedRunsLe.of_exact r2f)).thenDo (GuardedRunsLe.of_exact r2g)).thenDo
          (GuardedRunsLe.of_exact r2h)).mono (by omega) (by omega)
      refine ⟨s2h, hr_2_2h, hpc2h,
        FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hr2h r).trans ((hr2g r).trans ((hr2f r hnr.1).trans ((hr2e r).trans ((hr2d r hnr.2).trans
            ((hr2c r hnr.2).trans (hr2b r hnr.1))))))) hregs2a,
        hmem_s_2h,
        by rw [rdW_of_mem_eq hm2h,
            hfr2g _ (by simp only [AS18Layout.as18Base, OFF_AS18_RA_SUB, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by unfold OFF_AS18_RA_SUB; omega),
            rdW_of_mem_eq hm2f,
            hfr2e _ (by simp only [AS18Layout.as18Base, OFF_AS18_RA_SUB, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega) (by simp only [AS18Layout.curVecAddr, OFF_AS18_RA_SUB, OFF_AS18_CUR_VEC]; omega),
            rdW_of_mem_eq (hm2d.trans (hm2c.trans (hm2b.trans hm2a))),
            hmem2 _ (by simp only [AS18Layout.as18Base, OFF_AS18_RA_SUB, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
              (by rintro (h|h) <;> simp only [InRange, AS18Layout.expBufAddr, OFF_AS18_RA_SUB, OFF_AS18_EXP_BUF] at h <;> omega),
            hra1, hra],
        by rw [rdW_of_mem_eq hm2h, show al.as18Base + OFF_AS18_U = al.as18Base + 96 from rfl, hwr2g, hx5_2f_val],
        fun w hw => ?_, fun w hw => ?_⟩
      · have hm44 : m ≤ 44 := hm
        by_cases heq : w.val = rem
        · simp only [heq, ↓reduceIte]
          rw [rdW_of_mem_eq hm2h, hfr2g _ (by simp only [AS18Layout.curVecAddr, AS18Layout.as18Base, OFF_AS18_CUR_VEC, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by simp only [AS18Layout.curVecAddr, OFF_AS18_CUR_VEC]; omega), rdW_of_mem_eq hm2f, hcv_2e]
        · simp only [heq, ↓reduceIte]
          rw [rdW_of_mem_eq hm2h, hfr2g _ (by simp only [AS18Layout.curVecAddr, AS18Layout.as18Base, OFF_AS18_CUR_VEC, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by simp only [AS18Layout.curVecAddr, OFF_AS18_CUR_VEC]; omega), rdW_of_mem_eq hm2f,
            hfr2e _ (by simp only [AS18Layout.curVecAddr, AS18Layout.as18Base, OFF_AS18_CUR_VEC, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
              (by simp only [AS18Layout.curVecAddr]; omega),
            rdW_of_mem_eq (hm2d.trans (hm2c.trans (hm2b.trans hm2a))),
            hmem2 _ (by simp only [AS18Layout.curVecAddr, AS18Layout.as18Base, OFF_AS18_CUR_VEC, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
              (by rintro (h|h) <;> simp only [InRange, AS18Layout.curVecAddr, AS18Layout.expBufAddr, OFF_AS18_CUR_VEC, OFF_AS18_EXP_BUF] at h <;> omega)]
          exact hcur1 w (by omega)
      · by_cases heq : w.val = rem
        · simp only [heq, ↓reduceIte]
          have hctr_le := kleinCenterInt_abs_le hstop hu_lt hMU_abs (fun v hv => hcur_abs v (by omega))
          have hc0_le : |kleinC0 ctr| ≤ (2 : Int) ^ 17 * ((2 : Int) ^ (m - 1 - rem) - 1) + 1 := by
            unfold kleinC0
            have h1 := abs_le.mp hctr_le
            rw [abs_le]
            constructor
            · have hle : (-((2 : Int) ^ 17 * ((2 : Int) ^ (m - 1 - rem) - 1) + 1)) * (2 : Int) ^ FP_P ≤ ctr := by
                have := two_pow_pos_int_kl FP_P; nlinarith
              exact (Int.le_ediv_iff_mul_le (two_pow_pos_int_kl FP_P)).mpr hle
            · have hlt : ctr < ((2 : Int) ^ 17 * ((2 : Int) ^ (m - 1 - rem) - 1) + 1) * (2 : Int) ^ FP_P := by
                have := two_pow_pos_int_kl FP_P; nlinarith
              exact ((Int.ediv_lt_iff_lt_mul (two_pow_pos_int_kl FP_P)).mpr hlt).le
          have hz_le : |z| ≤ |kleinC0 ctr| + (2 : Int) ^ 16 := by
            have := abs_sub_abs_le_abs_sub z (kleinC0 ctr)
            rw [show AS18_KLEIN_B - 1 = 16 from rfl] at hz_diff; omega
          have : (2 : Int) ^ 17 * ((2 : Int) ^ (m - 1 - rem) - 1) + 1 + (2 : Int) ^ 16 ≤
              (2 : Int) ^ 17 * (2 : Int) ^ (m - 1 - rem) := by omega
          exact hz_le.trans (by linarith)
        · simp only [heq, ↓reduceIte]; exact hcur_abs w (by omega)
    -- Compose r1 (det) -> h1d (rand) -> hpost (det) -> ih (rand)
    have hstep_z := (r1.thenRand h1d).thenDet (S2 := 30) (C2 := 30)
      (Post2 := fun z s3 =>
        s3.pc = BitVec.ofNat 64 (4096 + 4 * 2150) ∧
        FPRegs al.bl.lay s3 ∧
        MemExcept s s3 (KlMod al) ∧
        rdW s3 (al.as18Base + OFF_AS18_RA_SUB) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        rdW s3 (al.as18Base + OFF_AS18_U) = BitVec.ofInt 64 ((rem : Int) - 1) ∧
        (∀ w : Fin m, rem ≤ w.val →
          rdW s3 (al.curVecAddr w.val) = BitVec.ofInt 64 (if w.val = rem then z else cur w)) ∧
        (∀ w : Fin m, rem ≤ w.val →
          |(if w.val = rem then z else cur w)| ≤ (2 : Int) ^ 17 * (2 : Int) ^ (m - 1 - w.val))) hpost
    have hbind := hstep_z.bind (Post2 := fun _ (x : Fin m → Int) sf =>
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs al.bl.lay sf ∧
      MemExcept s sf (KlMod al) ∧
      (∀ w : Fin m, rdW sf (al.curVecAddr w.val) = BitVec.ofInt 64 (x w)) ∧
      (∀ w : Fin m, |x w| ≤ (2 : Int) ^ 17 * (2 : Int) ^ (m - 1 - w.val)))
      fun z s3 ⟨hpc3, hregs3, hmem3, hra3, hu3, hcur3, hcur3_abs⟩ => by
      have hpos3 : rdW s3 (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos := by
        rw [hmem3 _ (by unfold AS18Layout.as18Base OFF_AS18_POS AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
          (by rintro (h|h|h|h|h|h|h|h|h) <;>
              simp only [InRange, AS18Layout.curVecAddr, AS18Layout.expBufAddr, AS18Layout.centerAddr,
                AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_POS, OFF_AS18_RA_SUB, OFF_AS18_U,
                OFF_AS18_V, OFF_AS18_CUR_VEC, OFF_AS18_EXP_BUF, OFF_AS18_CENTER, OFF_AS18_TMP1,
                OFF_AS18_TMP2, FP_L_W, AS18_BETA] at h <;> omega)]
        exact hpos
      have hm3_w : rdW s3 (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 m := by
        rw [hmem3 _ (by unfold AS18Layout.as18Base OFF_AS18_M AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
          (by rintro (h|h|h|h|h|h|h|h|h) <;>
              simp only [InRange, AS18Layout.curVecAddr, AS18Layout.expBufAddr, AS18Layout.centerAddr,
                AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_M, OFF_AS18_RA_SUB, OFF_AS18_U,
                OFF_AS18_V, OFF_AS18_CUR_VEC, OFF_AS18_EXP_BUF, OFF_AS18_CENTER, OFF_AS18_TMP1,
                OFF_AS18_TMP2, FP_L_W, AS18_BETA] at h <;> omega)]
        exact hm_w
      have hpi3 : getU s3 al.piOverS2Addr 4 = pi_over_s2 := by
        rw [getU_of_rdW_eq (fun j hj => hmem3 _
          (by unfold AS18Layout.piOverS2Addr AS18Layout.as18Base OFF_AS18_PI_OVER_S2 AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega)
          (by rintro (h|h|h|h|h|h|h|h|h) <;>
              simp only [InRange, AS18Layout.piOverS2Addr, AS18Layout.curVecAddr, AS18Layout.expBufAddr,
                AS18Layout.centerAddr, AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_PI_OVER_S2,
                OFF_AS18_RA_SUB, OFF_AS18_U, OFF_AS18_V, OFF_AS18_CUR_VEC, OFF_AS18_EXP_BUF,
                OFF_AS18_CENTER, OFF_AS18_TMP1, OFF_AS18_TMP2, FP_L_W, AS18_BETA] at h <;> omega))]
        exact hpi
      have hD3 : ∀ u < m, getS s3 (al.bl.lay.dAddr (pos + u)) FP_L_W = D (pos + u) := fun u hu => by
        have hd_end := kl_dAddr_end_le_sbEnd al.bl.lay (i := pos + u) (by omega)
        have hd_sb : al.bl.lay.sb + 256 ≤ al.bl.lay.dAddr (pos + u) := by
          simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
        have hsb_lt_base : al.bl.lay.sbEnd ≤ al.as18Base := by
          simp only [AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase]; omega
        have hbase_lt64 : al.as18Base < 2 ^ 64 := by
          simp only [AS18Layout.as18Base] at hlt_as18 ⊢; omega
        rw [getS_of_rdW_eq (fun j hj => hmem3 _
          (by omega)
          (by rintro (h|h|h|h|h|h|h|h|h) <;>
              simp only [InRange, AS18Layout.curVecAddr, AS18Layout.expBufAddr, AS18Layout.centerAddr,
                AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_RA_SUB, OFF_AS18_U, OFF_AS18_V,
                OFF_AS18_CUR_VEC, OFF_AS18_EXP_BUF, OFF_AS18_CENTER, OFF_AS18_TMP1, OFF_AS18_TMP2,
                FP_L_W, AS18_BETA] at h <;> omega))]
        exact hD u hu
      have hMU3 : ∀ a b, a < k → b < a → getS s3 (al.bl.lay.muAddr a b) FP_L_MU = MU a b := fun a b ha hb => by
        have hmu_end := kl_muAddr_end_le_sbEnd al.bl.lay ha hb
        have hmu_sb : al.bl.lay.sb + 256 ≤ al.bl.lay.muAddr a b := by
          simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
        have hsb_lt_base : al.bl.lay.sbEnd ≤ al.as18Base := by
          simp only [AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase]; omega
        have hbase_lt64 : al.as18Base < 2 ^ 64 := by
          simp only [AS18Layout.as18Base] at hlt_as18 ⊢; omega
        rw [getS_of_rdW_eq (fun j hj => hmem3 _
          (by omega)
          (by rintro (h|h|h|h|h|h|h|h|h) <;>
              simp only [InRange, AS18Layout.curVecAddr, AS18Layout.expBufAddr, AS18Layout.centerAddr,
                AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_RA_SUB, OFF_AS18_U, OFF_AS18_V,
                OFF_AS18_CUR_VEC, OFF_AS18_EXP_BUF, OFF_AS18_CENTER, OFF_AS18_TMP1, OFF_AS18_TMP2,
                FP_L_W, AS18_BETA] at h <;> omega))]
        exact hMU a b ha hb
      exact (ih s3 (fun w => if w.val = rem then z else cur w) (by omega) hcur3_abs hpc3 hregs3 hra3
        hpos3 hm3_w hu3 hpi3 hcur3 hD3 hMU3).weaken le_rfl le_rfl (fun x sf ⟨hpcf, hregsf, hmemf, hcurf, habsf⟩ => ⟨hpcf, hregsf, hmem3.trans hmemf, hcurf, habsf⟩)
    unfold rv64KleinLoop
    exact hbind.weaken (by unfold cyKleinStep; rw [Nat.succ_mul]; omega) (by unfold cyKleinStep; rw [Nat.succ_mul]; omega) (fun _ _ ⟨_, h⟩ => h)

/-- **Certified RV64IM `as18_klein_sample` (`2145..2284`)**:
Exact `RandSpec` equivalence to `rv64KleinSample D MU pi_over_s2 pos m`, writing
the sampled coordinate vector `x : Fin m → Int` into `cur_vec[0..m-1]` with
`|x w| ≤ 2^15 * 2^(m - 1 - w.val)`, preserving `FPRegs`, modifying ONLY `KlMod al`,
and bounded by `cyKlein m` cycles on ALL execution paths! -/
theorem run_as18_klein_sample {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {s : State}
    {D : Nat → Int} {MU : Nat → Nat → Int} {pi_over_s2 pos m ret : Nat}
    (hk1 : 1 ≤ k) (hstop : pos + m ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ AS18_BETA)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hD_nn : ∀ u < m, 0 ≤ D (pos + u))
    (hD_lt : ∀ u < m, D (pos + u) < (2 : Int) ^ (64 * FP_L_W - 1))
    (hMU_abs : ∀ a b, a < k → b < a → |MU a b| ≤ (2 : Int) ^ FP_P)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_as18_klein_sample))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs al.bl.lay s)
    (hpos : rdW s (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos)
    (hm_w : rdW s (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 m)
    (hpi : getU s al.piOverS2Addr 4 = pi_over_s2)
    (hD : ∀ u < m, getS s (al.bl.lay.dAddr (pos + u)) FP_L_W = D (pos + u))
    (hMU : ∀ a b, a < k → b < a → getS s (al.bl.lay.muAddr a b) FP_L_MU = MU a b) :
    RandSpec regions s (cyKlein m) (cyKlein m)
      (rv64KleinSample D MU pi_over_s2 pos m)
      (fun x sf =>
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs al.bl.lay sf ∧
        MemExcept s sf (KlMod al) ∧
        (∀ w : Fin m, rdW sf (al.curVecAddr w.val) = BitVec.ofInt 64 (x w)) ∧
        (∀ w : Fin m, |x w| ≤ (2 : Int) ^ 17 * (2 : Int) ^ (m - 1 - w.val))) := by
  have hlt_as18 := al.has18_lt
  have hw_ra := al.hdr_word_ok (w := 1) (by unfold AS18_HDR_WORDS; omega)
  have hw_m  := (al.hdr_word_ok (w := 8) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_u  := al.hdr_word_ok (w := 12) (by unfold AS18_HDR_WORDS; omega)
  -- 2145..2149: as18_get_base; sd RA_SUB, x1; ld x5, M; addi x5, x5, -1; sd U, x5
  obtain ⟨s1, r1, hpc1, hm1_eq, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2145) (by omega) hpc dec_2145
    (pc_jal_bwd (idx := 2145) (off := 2096272) (target := 1925) (by decide) (by decide) (by omega) (by omega)) hregs
  have hregs1 := fpRegs_of_as18_get_base hr1 hregs
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 2146) (addr := al.as18Base + 8) (by omega) hpc1 dec_2146
    (by rw [hx28_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    hw_ra.1 hw_ra.2.1 hw_ra.2.2
  have hra_2 : rdW s2 (al.as18Base + OFF_AS18_RA_SUB) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [show OFF_AS18_RA_SUB = 8 from rfl, hwr2, hr1 .x1 (by decide) (by decide) (by decide), hra]
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
    (idx := 2147) (rd := .x5) (addr := al.as18Base + 64) (by omega) hpc2 dec_2147
    (by rw [hr2 .x28, hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
  have hx5_3_val : s3.getReg .x5 = BitVec.ofNat 64 m := by
    rw [hx5_3, hfr2 _ (by unfold AS18Layout.as18Base AS18_EXTRA_WORDS AS18_HDR_WORDS at *; omega) (by omega),
        rdW_of_mem_eq hm1_eq, show al.as18Base + 64 = al.as18Base + OFF_AS18_M from rfl, hm_w]
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_addi_imm_kl (regions := regions) (s := s3)
    (idx := 2148) (rd := .x5) (rs1 := .x5) (imm := (4095 : BitVec 12)) (by omega) hpc3 dec_2148 (by decide)
  have hx5_4_val : s4.getReg .x5 = BitVec.ofInt 64 ((m : Int) - 1) := by
    rw [hx5_4, hx5_3_val, show signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) by decide,
        ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]; rfl
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (regions := regions) (s := s4)
    (idx := 2149) (addr := al.as18Base + 96) (by omega) hpc4 dec_2149
    (by rw [hr4 .x28 (by decide), hr3 .x28 (by decide), hr2 .x28, hx28_1,
            show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hw_u.1 hw_u.2.1 hw_u.2.2
  have hregs5 : FPRegs al.bl.lay s5 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr5 r).trans ((hr4 r hnr).trans ((hr3 r hnr).trans (hr2 r)))) hregs1
  have hmem_s_5 : MemExcept s s5 (fun a => a = al.as18Base + OFF_AS18_RA_SUB ∨ a = al.as18Base + OFF_AS18_U) := fun a ha hnot => by
    rw [hfr5 a ha (fun h => hnot (Or.inr (by subst h; rfl))), rdW_of_mem_eq (hm4.trans hm3),
        hfr2 a ha (fun h => hnot (Or.inl (by subst h; rfl))), rdW_of_mem_eq hm1_eq]
  have hr_pre : GuardedRunsLe regions s s5 20 20 :=
    ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega)
  have hsb_lt_base : al.bl.lay.sbEnd ≤ al.as18Base := by
    simp only [AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase]; omega
  have hbase_lt64 : al.as18Base < 2 ^ 64 := by
    simp only [AS18Layout.as18Base] at hlt_as18 ⊢; omega
  have hloop := kl_u_loop_rand al (pi_over_s2 := pi_over_s2) hk1 hstop hm hret hD_nn hD_lt hMU_abs m s5 (fun _ => 0) le_rfl
    (fun w hw => absurd hw (by omega)) hpc5 hregs5
    (by rw [hfr5 _ (by simp only [AS18Layout.as18Base, OFF_AS18_RA_SUB, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by unfold OFF_AS18_RA_SUB; omega), rdW_of_mem_eq (hm4.trans hm3), hra_2])
    (by rw [hmem_s_5 _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by rintro (h|h) <;> simp only [OFF_AS18_POS, OFF_AS18_RA_SUB, OFF_AS18_U] at h <;> omega)]; exact hpos)
    (by rw [hmem_s_5 _ (by simp only [AS18Layout.as18Base, OFF_AS18_M, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by rintro (h|h) <;> simp only [OFF_AS18_M, OFF_AS18_RA_SUB, OFF_AS18_U] at h <;> omega)]; exact hm_w)
    (hwr5.trans hx5_4_val)
    (by rw [getU_of_rdW_eq (fun j hj => hmem_s_5 _
          (by simp only [AS18Layout.piOverS2Addr, AS18Layout.as18Base, OFF_AS18_PI_OVER_S2, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
          (by rintro (h|h) <;> simp only [AS18Layout.piOverS2Addr, OFF_AS18_PI_OVER_S2, OFF_AS18_RA_SUB, OFF_AS18_U] at h <;> omega))]; exact hpi)
    (fun w hw => absurd hw (by omega))
    (fun u hu => by
      have hd_end := kl_dAddr_end_le_sbEnd al.bl.lay (i := pos + u) (by omega)
      rw [getS_of_rdW_eq (fun j hj => hmem_s_5 _ (by omega)
        (by rintro (h|h) <;> simp only [OFF_AS18_RA_SUB, OFF_AS18_U] at h <;> omega))]
      exact hD u hu)
    (fun a b ha hb => by
      have hmu_end := kl_muAddr_end_le_sbEnd al.bl.lay ha hb
      rw [getS_of_rdW_eq (fun j hj => hmem_s_5 _ (by omega)
        (by rintro (h|h) <;> simp only [OFF_AS18_RA_SUB, OFF_AS18_U] at h <;> omega))]
      exact hMU a b ha hb)
  exact (hr_pre.thenRand hloop).weaken (S' := cyKlein m) (C' := cyKlein m)
    (by unfold cyKlein; omega) (by unfold cyKlein; omega)
    (fun x sf ⟨hpcf, hregsf, hmemf, hcurf, habsf⟩ =>
      ⟨hpcf, hregsf, (hmem_s_5.mono fun a ha => by rcases ha with h|h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]).trans hmemf, hcurf, habsf⟩)

end HermiteSVP.Gen


