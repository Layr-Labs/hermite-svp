import Submission.GenAS18Klein

/-!
# AS18 Exact-SVP Oracle: Pure Functional Model & Deterministic Sub-Loops (`GenAS18OraclePre`)

Defines the exact pure functional & `ProbComp` model of `as18_oracle` (`2435..2713`) and certifies
all deterministic sub-loops:
1. `or_trim_lp` (`2440..2459`): trailing-trim `m → m_trim` while `D[pos + m - 1] > D[pos]`.
2. `or_dmax_lp` (`2484..2515`): compute `D_max = max_{0 ≤ u < m_trim} D[pos + u]` into `CENTER`.
3. `or_init_pi` (`2516..2560`): compute `pi_over_s2 = floor(AS18_PI81_W64 * 2^512 / D_max)` via `bi_div_u`.
4. `or_coset_lp` (`2589..2598`): compute `coset_idx = ∑_{u=0}^{m-1} ((cur_vec[u] & 1) << u)`.
5. `or_avg_lp` (`2620..2635`): compute `diff = (slot - cur) >> 1`, `avg = (slot + cur) >> 1`, and `nz = ⋁ diff[u]`.
6. `or_lad_next` (`2678..2710`): scale `pi_over_s2 ← floor(pi_over_s2 * 4871 / 4096)` and `ladder += 1`.
-/

set_option maxHeartbeats 2000000

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP HermiteSVP.AS18

-- =====================================================================
-- 1. Pure Functional & `ProbComp` Model of `as18_oracle`
-- =====================================================================

/-- Number of samples per ladder: `K = 2^114` (`SAMPLE_HI < 2^50`, `SAMPLE_LO < 2^64`). -/
def AS18_ORACLE_K_SHIFT : Nat := 50
def AS18_ORACLE_K : Nat := 2 ^ (64 + AS18_ORACLE_K_SHIFT)
def AS18_ORACLE_LADDERS : Nat := 4

/-- `floor((π / 81) * 2^64) = 0x09edd1e8_66c91f80`. -/
def AS18_PI81_HI : Nat := 0x09edd1e8
def AS18_PI81_LO : Nat := 0x66c91f80
def AS18_PI81_W64 : Nat := AS18_PI81_HI * 2 ^ 32 + AS18_PI81_LO

/-- Pure trailing-trim matching `or_trim_lp` (`2440..2459`). -/
def oracleTrim (D : Nat → Int) (pos : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | m + 2 => if D (pos + (m + 1)) > D pos then oracleTrim D pos (m + 1) else m + 2

theorem oracleTrim_le (D : Nat → Int) (pos m : Nat) : oracleTrim D pos m ≤ m := by
  induction m with
  | zero => simp [oracleTrim]
  | succ m ih =>
    cases m with
    | zero => simp [oracleTrim]
    | succ m =>
      unfold oracleTrim
      split_ifs <;> omega

theorem oracleTrim_pos (D : Nat → Int) (pos m : Nat) (hm : 1 ≤ m) : 1 ≤ oracleTrim D pos m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [oracleTrim]
    | succ m =>
      unfold oracleTrim
      split_ifs
      · exact ih (by omega)
      · omega

theorem oracleTrim_gt (D : Nat → Int) (pos m : Nat) :
    ∀ j, oracleTrim D pos m ≤ j → j < m → D pos < D (pos + j) := by
  induction m with
  | zero => intro j _ h; omega
  | succ m ih =>
    cases m with
    | zero => intro j h1 h2; simp [oracleTrim] at h1; omega
    | succ m =>
      intro j hj1 hj2
      unfold oracleTrim at hj1
      split_ifs at hj1 with hgt
      · by_cases hjeq : j = m + 1
        · subst hjeq; exact hgt
        · exact ih j hj1 (by omega)
      · omega

theorem oracleTrim_last_le (D : Nat → Int) (pos m : Nat) (h2 : 2 ≤ oracleTrim D pos m) :
    D (pos + (oracleTrim D pos m - 1)) ≤ D pos := by
  induction m with
  | zero => simp [oracleTrim] at h2
  | succ m ih =>
    cases m with
    | zero => simp [oracleTrim] at h2
    | succ m =>
      unfold oracleTrim at h2 ⊢
      split_ifs at h2 ⊢ with hgt
      · exact ih h2
      · change D (pos + (m + 1)) ≤ D pos; omega

/-- Pure `D_max` over `u ∈ [0, m)` matching `or_dmax_lp` (`2484..2515`). -/
def oracleDMaxLoop (D : Nat → Int) (pos : Nat) : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc =>
      let prev := oracleDMaxLoop D pos n acc
      if prev < D (pos + n) then D (pos + n) else prev

def oracleDMax (D : Nat → Int) (pos m : Nat) : Int :=
  oracleDMaxLoop D pos m (D pos)

theorem oracleDMaxLoop_ge_acc (D : Nat → Int) (pos n : Nat) (acc : Int) :
    acc ≤ oracleDMaxLoop D pos n acc := by
  induction n with
  | zero => simp [oracleDMaxLoop]
  | succ n ih =>
    dsimp only [oracleDMaxLoop]; split_ifs <;> omega

theorem oracleDMaxLoop_ge (D : Nat → Int) (pos n : Nat) (acc : Int) :
    ∀ u < n, D (pos + u) ≤ oracleDMaxLoop D pos n acc := by
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    intro u hu
    dsimp only [oracleDMaxLoop]
    by_cases hlt : u < n
    · have h1 := ih u hlt
      split_ifs <;> omega
    · have hu_eq : u = n := by omega
      subst hu_eq
      split_ifs <;> omega

theorem oracleDMaxLoop_mem (D : Nat → Int) (pos n : Nat) (acc : Int) :
    oracleDMaxLoop D pos n acc = acc ∨ ∃ u < n, oracleDMaxLoop D pos n acc = D (pos + u) := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    dsimp only [oracleDMaxLoop]
    split_ifs with hlt
    · right; exact ⟨n, by omega, rfl⟩
    · rcases ih with h | ⟨u, hu, heq⟩
      · left; exact h
      · right; exact ⟨u, by omega, heq⟩

theorem oracleDMax_ge (D : Nat → Int) (pos m : Nat) :
    ∀ u < m, D (pos + u) ≤ oracleDMax D pos m :=
  oracleDMaxLoop_ge D pos m (D pos)

theorem oracleDMax_mem (D : Nat → Int) (pos m : Nat) (hm : 1 ≤ m) :
    ∃ u < m, oracleDMax D pos m = D (pos + u) := by
  unfold oracleDMax
  rcases oracleDMaxLoop_mem D pos m (D pos) with h | ⟨u, hu, heq⟩
  · exact ⟨0, by omega, by simpa using h⟩
  · exact ⟨u, hu, heq⟩

/-- Initial `pi_over_s2` in Q192 matching `2516..2560`. -/
def oracleInitPi (dmax : Int) : Nat :=
  (AS18_PI81_W64 * 2 ^ 512) / dmax.toNat

/-- Ladder scaling `pi_over_s2 ← floor(pi_over_s2 * 4871 / 4096)` matching `2678..2710`. -/
def oracleScalePi (pi : Nat) : Nat :=
  (pi * 4871) / 4096

/-- Mod-2 coset index `∑_{u=0}^{m-1} ((cur u & 1) << u) ∈ [0, 2^m)`. -/
def cosetIdx (m : Nat) (cur : Fin m → Int) : Nat :=
  ∑ u : Fin m, if (cur u) % 2 = 0 then 0 else 2 ^ u.val

theorem cosetIdx_lt {m : Nat} (cur : Fin m → Int) : cosetIdx m cur < 2 ^ m := by
  unfold cosetIdx
  have h1 : (∑ u : Fin m, if cur u % 2 = 0 then 0 else 2 ^ u.val) ≤
      ∑ u : Fin m, 2 ^ u.val :=
    Finset.sum_le_sum fun u _ => by split_ifs <;> [exact Nat.zero_le _; exact le_rfl]
  have h2 : ∑ u : Fin m, 2 ^ u.val = 2 ^ m - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) m]
    clear h1 cur
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-- Pure state of the streaming `T`-level `2^β`-slot coset table + incumbent shortest vector. -/
structure OracleState (m : Nat) where
  table : Fin AS18_T → Fin (2 ^ AS18_BETA) → Option (Fin m → Int)
  found : Bool
  bestNorm : Int
  bestC : Fin m → Int

/-- Clear the entire streaming coset table (`O(1)` via `gen_id += 1` in RV64IM). -/
def OracleState.clearTable {m : Nat} (st : OracleState m) : OracleState m :=
  { st with table := fun _ _ => none }

/-- Update a single slot `(t, idx)` of `st.table`. -/
def OracleState.setSlot {m : Nat} (st : OracleState m)
    (t : Fin AS18_T) (idx : Fin (2 ^ AS18_BETA)) (v : Option (Fin m → Int)) : OracleState m :=
  { st with table := fun t' idx' => if t' = t ∧ idx' = idx then v else st.table t' idx' }

/-- Pure deterministic streaming push matching `or_lvl_lp` (`2582..2668`). -/
def oraclePush (D : Nat → Int) (MU : Nat → Nat → Int) (pos m : Nat) (hm : m ≤ AS18_BETA) :
    Nat → OracleState m → (Fin m → Int) → OracleState m
  | 0, st, _ => st
  | rem + 1, st, cur =>
      let lvl := AS18_T - (rem + 1)
      if hlvl : lvl < AS18_T then
        let cidx := cosetIdx m cur
        have hcidx : cidx < 2 ^ AS18_BETA :=
          lt_of_lt_of_le (cosetIdx_lt cur) (Nat.pow_le_pow_right (by decide) hm)
        let tFin : Fin AS18_T := ⟨lvl, hlvl⟩
        let iFin : Fin (2 ^ AS18_BETA) := ⟨cidx, hcidx⟩
        match st.table tFin iFin with
        | none => st.setSlot tFin iFin (some cur)
        | some slot =>
            let st1 := st.setSlot tFin iFin none
            let diff : Fin m → Int := fun u => (slot u - cur u) / 2
            let avg  : Fin m → Int := fun u => (slot u + cur u) / 2
            let st2 :=
              if (∃ u : Fin m, diff u ≠ 0) ∧ as18ProjNorm MU D pos m diff < st1.bestNorm then
                { st1 with found := true, bestNorm := as18ProjNorm MU D pos m diff, bestC := diff }
              else st1
            oraclePush D MU pos m hm rem st2 avg
      else st

/-- Pure `ProbComp` model of one ladder (`K` independent Klein samples pushed into the table). -/
def oracleLadder (D : Nat → Int) (MU : Nat → Nat → Int) (pi_over_s2 pos m : Nat)
    (hm : m ≤ AS18_BETA) : Nat → OracleState m → ProbComp (OracleState m)
  | 0, st => pure st
  | K + 1, st => do
      let x ← rv64KleinSample D MU pi_over_s2 pos m
      let st' := oraclePush D MU pos m hm AS18_T st x
      oracleLadder D MU pi_over_s2 pos m hm K st'

/-- Pure `ProbComp` model of `L` ladders with `O(1)` table clearing and `4871/4096` scaling. -/
def oracleLadders (D : Nat → Int) (MU : Nat → Nat → Int) (pos m : Nat)
    (hm : m ≤ AS18_BETA) : Nat → Nat → OracleState m → ProbComp (OracleState m)
  | 0, _, st => pure st
  | L + 1, pi_over_s2, st => do
      let st' ← oracleLadder D MU pi_over_s2 pos m hm AS18_ORACLE_K st.clearTable
      oracleLadders D MU pos m hm L (oracleScalePi pi_over_s2) st'

/-- Top-level pure `ProbComp` model of `as18_oracle` (`2435..2713`). -/
def rv64AS18Oracle (D : Nat → Int) (MU : Nat → Nat → Int) (pos m : Nat)
    (hm : m ≤ AS18_BETA) : ProbComp (Nat × Bool × (Fin (oracleTrim D pos m) → Int)) :=
  let m' := oracleTrim D pos m
  if h2 : m' < 2 then
    pure (m', false, fun _ => 0)
  else
    let dmax := oracleDMax D pos m'
    let pi0 := oracleInitPi dmax
    let st0 : OracleState m' :=
      { table := fun _ _ => none, found := false, bestNorm := D pos, bestC := fun _ => 0 }
    do
      let stf ← oracleLadders D MU pos m' ((oracleTrim_le D pos m).trans hm)
        AS18_ORACLE_LADDERS pi0 st0
      return (m', stf.found, stf.bestC)

-- =====================================================================
-- 2. Address & BitVec Helpers
-- =====================================================================

/-- Memory modified by `or_trim_lp` (`2440..2459`): only `OFF_AS18_M`. -/
def OrTrimMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  a = al.as18Base + OFF_AS18_M

/-- Memory modified by `or_dmax_lp` (`2484..2515`): `OFF_AS18_U` and `CENTER`. -/
def OrDMaxMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  a = al.as18Base + OFF_AS18_U ∨ InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W)

/-- Memory modified by `or_init_pi` (`2516..2560`): `TMP1`, `TMP2`, `PI_OVER_S2`, `OFF_AS18_LADDER`, `sb` hdr. -/
def OrInitPiMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  InRange a al.tmp1Addr (al.tmp1Addr + 8 * FP_L_W) ∨
  InRange a al.tmp2Addr (al.tmp2Addr + 8 * (2 * FP_L_W)) ∨
  InRange a al.piOverS2Addr (al.piOverS2Addr + 8 * 4) ∨
  a = al.as18Base + OFF_AS18_LADDER ∨
  (InRange a al.bl.lay.sb (al.bl.lay.sb + 256) ∧ a ≠ al.bl.lay.sb + 104 ∧ a ≠ al.bl.lay.sb + 120)

/-- Memory modified by `or_lad_next` (`2678..2710`): `PI_OVER_S2` and `OFF_AS18_LADDER`. -/
def OrLadNextMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  InRange a al.piOverS2Addr (al.piOverS2Addr + 8 * 4) ∨
  a = al.as18Base + OFF_AS18_LADDER

private theorem or_dAddr_end_le_sbEnd {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {i : Nat} (hi : i < k) :
    lay.dAddr i + 8 * FP_L_W ≤ lay.sbEnd := by
  unfold FPLayout.dAddr FPLayout.sbEnd FPLayout.muBase FPLayout.muRowBase FPLayout.rBase
  have : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at this; omega

private theorem or_sb_le_base {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) : al.bl.lay.sb + 256 ≤ al.as18Base := by
  simp only [AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, FPLayout.sbEnd,
    FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
    FPLayout.bBase, FPLayout.tb]; omega

private theorem nat_lor_mul_two_pow {a b k : Nat} (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ k ih =>
    have ha' : a / 2 < 2 ^ k := by rw [pow_succ] at ha; omega
    have hsplit : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
    have hmul : b * 2 ^ (k + 1) = 2 * (b * 2 ^ k) := by rw [pow_succ]; ring
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hmul]
      have hmod0 : (2 * (b * 2 ^ k)) % 2 = 0 := by omega
      have hmod1 : (a + 2 * (b * 2 ^ k)) % 2 = a % 2 := by omega
      simp [hmod0, hmod1]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hmul]
      have hd1 : (2 * (b * 2 ^ k)) / 2 = b * 2 ^ k := by omega
      have hd2 : (a + 2 * (b * 2 ^ k)) / 2 = a / 2 + b * 2 ^ k := by omega
      rw [hd1, hd2, ← ih ha', Nat.testBit_or]

private theorem bv64_slt_true_of_lt {a b : Nat} (hab : a < b) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = true := by
  rw [BitVec.slt_eq_decide, decide_eq_true_eq]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [if_pos (by omega), if_pos (by omega)]
  omega

private theorem bv64_slt_false_of_ge {a b : Nat} (hab : b ≤ a) (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = false := by
  rw [BitVec.slt_eq_decide, decide_eq_false_iff_not]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [if_pos (by omega), if_pos (by omega)]
  omega

private theorem step_add_bv_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADD rd rs1 rs2)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 + s.getReg rs2 ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 + s.getReg rs2) hidx hpc hdec rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by rfl) hrd

private theorem step_addi_imm_or {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {imm : BitVec 12}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 + signExtend12 imm ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 + signExtend12 imm) hidx hpc hdec rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by rfl) hrd

private theorem step_srai_bv_or {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {sh : BitVec 6}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRAI rd rs1 sh)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.sshiftRight (s.getReg rs1) sh.toNat ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.sshiftRight (s.getReg rs1) sh.toNat) hidx hpc hdec rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by rfl) hrd

private theorem step_andi_bv_or {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {imm : BitVec 12}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ANDI rd rs1 imm)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 &&& signExtend12 imm ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 &&& signExtend12 imm) hidx hpc hdec rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by rfl) hrd

private theorem step_sll_bv_or {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLL rd rs1 rs2)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 <<< ((s.getReg rs2).toNat % 64) ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 <<< ((s.getReg rs2).toNat % 64)) hidx hpc hdec rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by rfl) hrd

private theorem step_or_bv_or {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.OR rd rs1 rs2)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 ||| s.getReg rs2 ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 ||| s.getReg rs2) hidx hpc hdec rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by rfl) hrd

private theorem step_slli_bv_or {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {sh : BitVec 6}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 sh)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 <<< sh.toNat ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 <<< sh.toNat) hidx hpc hdec rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by rfl) hrd

private theorem step_srli_bv_or {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {sh : BitVec 6}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs1 sh)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 >>> sh.toNat ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 >>> sh.toNat) hidx hpc hdec rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by rfl) hrd

private theorem step_sub_bv_or {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs1 - s.getReg rs2 ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r :=
  step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := s.getReg rs1 - s.getReg rs2) hidx hpc hdec rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by rfl) hrd

private theorem bv64_shr1_ofInt {x : Int} (hlo : -((2 : Int) ^ 62) ≤ x) (hhi : x < (2 : Int) ^ 62) :
    BitVec.sshiftRight (BitVec.ofInt 64 x) 1 = BitVec.ofInt 64 (x / 2) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have h1 : Int.bmod x (2 ^ 64) = x := Int.bmod_eq_of_le (by omega) (by omega)
  have h2 : Int.bmod (x / 2) (2 ^ 64) = x / 2 := Int.bmod_eq_of_le (by omega) (by omega)
  rw [h1, h2]
  exact Int.shiftRight_eq_div_pow x 1

private theorem bv64_andi1_ofInt (x : Int) :
    (BitVec.ofInt 64 x &&& signExtend12 (1 : BitVec 12)) =
      BitVec.ofNat 64 (if x % 2 = 0 then 0 else 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (signExtend12 (1 : BitVec 12)).toNat = 1 by decide,
      BitVec.toNat_ofInt]
  have hmod1 : ∀ n : Nat, n &&& 1 = n % 2 := fun n => by
    rw [Nat.and_one_is_mod]
  rw [hmod1]
  have heq : (x % (↑(2 ^ 64) : Int)).toNat % 2 = (if x % 2 = 0 then 0 else 1) := by
    have hnn : 0 ≤ x % (↑(2 ^ 64) : Int) := Int.emod_nonneg x (by decide)
    have h2 : (2 : Int) ∣ (↑(2 ^ 64) : Int) := by decide
    have hmod2 : (x % (↑(2 ^ 64) : Int)) % 2 = x % 2 := Int.emod_emod_of_dvd x h2
    have hcast : (((x % (↑(2 ^ 64) : Int)).toNat % 2 : Nat) : Int) = (x % (↑(2 ^ 64) : Int)) % 2 := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hnn]; rfl
    rw [hmod2] at hcast
    have hx2 := Int.emod_nonneg x (by decide : (2 : Int) ≠ 0)
    have hx2' := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2)
    split_ifs with h <;> omega
  rw [show ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 by norm_num, heq]
  split_ifs <;> decide

-- =====================================================================
-- 3. `or_trim_lp` (`2440..2459`): Trailing-Trim `m → m_trim`
-- =====================================================================

theorem or_trim_lp_spec {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {D : Nat → Int} {pos : Nat} (hk1 : 1 ≤ k) :
    ∀ (m : Nat) (s : State),
      pos + m ≤ k → m ≤ AS18_BETA →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_trim_lp) →
      FPRegs al.bl.lay s →
      rdW s (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos →
      rdW s (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 m →
      (∀ j < k, getS s (al.bl.lay.dAddr j) FP_L_W = D j) →
      ∃ sf : State, GuardedRunsLe regions s sf (15 + m * 200) (18 + m * 220) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_trim_done) ∧
        FPRegs al.bl.lay sf ∧
        MemExcept s sf (OrTrimMod al) ∧
        rdW sf (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 (oracleTrim D pos m) := by
  have hkN := al.bl.lay.hkN
  have hlt_as18 := al.has18_lt
  have hw_pos := (al.hdr_word_ok (w := 7) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_m := al.hdr_word_ok (w := 8) (by unfold AS18_HDR_WORDS; omega)
  intro m
  induction m with
  | zero =>
    intro s hstop hm hpc hregs _ hm_w _
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2440) (by omega) hpc dec_2440
      (pc_jal_bwd (idx := 2440) (off := 2095092) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2441) (rd := .x5) (addr := al.as18Base + 64) (by omega) hpc1 dec_2441
      (by rw [hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hw_m.toRead.1 hw_m.toRead.2.1 hw_m.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
      (idx := 2442) (rd := .x6) (rs1 := .x0) (a := 0) (off := 2) (by omega) hpc2 dec_2442 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 2443) (target := 2460) (by omega) hpc3 dec_2443 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, show al.as18Base + 64 = al.as18Base + OFF_AS18_M from rfl, hm_w,
              hx6_3, show (0 + 2 : Nat) = 2 by decide, bv64_slt_true_of_lt (by decide) (by decide), hpc3]
          simp only [↓reduceIte]
          exact congrArg s3.setPC (pc_branch_fwd (idx := 2443) (off := 68) (target := 2460) (by decide) (by decide)))
    have hmem4 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs al.bl.lay s4 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr4 r).trans ((hr3 r hnr.2).trans (hr2 r hnr.1))) hregs1
    exact ⟨s4, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by decide) (by decide),
      hpc4, hregs4, MemExcept.of_mem_eq hmem4 _, by rw [rdW_of_mem_eq hmem4, hm_w]; rfl⟩
  | succ m ih =>
    intro s hstop hm hpc hregs hpos hm_w hD
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2440) (by omega) hpc dec_2440
      (pc_jal_bwd (idx := 2440) (off := 2095092) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2441) (rd := .x5) (addr := al.as18Base + 64) (by omega) hpc1 dec_2441
      (by rw [hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hw_m.toRead.1 hw_m.toRead.2.1 hw_m.toRead.2.2 (by decide)
    have hx5_2_val : s2.getReg .x5 = BitVec.ofNat 64 (m + 1) := by
      rw [hx5_2, rdW_of_mem_eq hm1]; exact hm_w
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
      (idx := 2442) (rd := .x6) (rs1 := .x0) (a := 0) (off := 2) (by omega) hpc2 dec_2442 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    cases m with
    | zero =>
      obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
        (idx := 2443) (target := 2460) (by omega) hpc3 dec_2443 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]
            rw [hr3 .x5 (by decide), hx5_2_val, hx6_3, show (0 + 2 : Nat) = 2 by decide,
                bv64_slt_true_of_lt (by decide) (by decide), hpc3]
            simp only [↓reduceIte]
            exact congrArg s3.setPC (pc_branch_fwd (idx := 2443) (off := 68) (target := 2460) (by decide) (by decide)))
      have hmem4 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
      have hregs4 : FPRegs al.bl.lay s4 := FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr4 r).trans ((hr3 r hnr.2).trans (hr2 r hnr.1))) hregs1
      exact ⟨s4, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by decide) (by decide),
        hpc4, hregs4, MemExcept.of_mem_eq hmem4 _, by rw [rdW_of_mem_eq hmem4, hm_w]; rfl⟩
    | succ m' =>
      have hm44 : m' + 2 ≤ 44 := hm
      obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
        (idx := 2443) (target := 2444) (by omega) hpc3 dec_2443 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]
            rw [hr3 .x5 (by decide), hx5_2_val, hx6_3, show (0 + 2 : Nat) = 2 by decide,
                bv64_slt_false_of_ge (by omega) (by omega), hpc3]
            simp only [Bool.false_eq_true, ite_false, pc_add4])
      have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
        (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1))
      have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 (m' + 2) := (hr4 .x5).trans ((hr3 .x5 (by decide)).trans hx5_2_val)
      have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
      -- 2444..2453: compute &D[pos + m' + 1], &D[pos], call bi_cmp_s(..., 14) -> ret 2454
      obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
        (idx := 2444) (rd := .x7) (addr := al.as18Base + 56) (by omega) hpc4 dec_2444
        (by rw [hx28_4, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hw_pos.1 hw_pos.2.1 hw_pos.2.2 (by decide)
      have hx7_5_val : s5.getReg .x7 = BitVec.ofNat 64 pos := by rw [hx7_5, rdW_of_mem_eq hm4_s]; exact hpos
      obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_add_bv_ex (regions := regions) (s := s5)
        (idx := 2445) (rd := .x6) (rs1 := .x7) (rs2 := .x5) (by omega) hpc5 dec_2445 (by decide)
      have hx6_6_val : s6.getReg .x6 = BitVec.ofNat 64 (pos + (m' + 2)) := by
        rw [hx6_6, hx7_5_val, hr5 .x5 (by decide), hx5_4, ← BitVec.ofNat_add]
      obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_addi_neg1_ex (regions := regions) (s := s6)
        (idx := 2446) (rd := .x6) (rs1 := .x6) (a := pos + (m' + 2)) (by omega) hpc6 dec_2446 hx6_6_val
        (by omega) (by unfold FP_N at hkN; omega) (by decide)
      obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ := step_addi_nat_ex (regions := regions) (s := s7)
        (idx := 2447) (rd := .x29) (rs1 := .x0) (a := 0) (off := 112) (by omega) hpc7 dec_2447 (getReg_x0 _)
        (by decide) (by decide) (by decide)
      obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_mul_nat_ex (regions := regions) (s := s8)
        (idx := 2448) (rd := .x6) (rs1 := .x6) (rs2 := .x29) (a := pos + (m' + 2) - 1) (b := 112)
        (by omega) hpc8 dec_2448 ((hr8 .x6 (by decide)).trans hx6_7) (by simpa using hx29_8) (by decide)
      obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_add_bv_ex (regions := regions) (s := s9)
        (idx := 2449) (rd := .x10) (rs1 := .x23) (rs2 := .x6) (by omega) hpc9 dec_2449 (by decide)
      obtain ⟨s11, r11, hpc11, hm11, hx7_11, hr11⟩ := step_mul_nat_ex (regions := regions) (s := s10)
        (idx := 2450) (rd := .x7) (rs1 := .x7) (rs2 := .x29) (a := pos) (b := 112)
        (by omega) hpc10 dec_2450
        ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans ((hr8 .x7 (by decide)).trans
          ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_5_val)))))
        ((hr10 .x29 (by decide)).trans ((hr9 .x29 (by decide)).trans (by simpa using hx29_8))) (by decide)
      obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_add_bv_ex (regions := regions) (s := s11)
        (idx := 2451) (rd := .x11) (rs1 := .x23) (rs2 := .x7) (by omega) hpc11 dec_2451 (by decide)
      obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ := step_addi_nat_ex (regions := regions) (s := s12)
        (idx := 2452) (rd := .x12) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc12 dec_2452 (getReg_x0 _)
        (by decide) (by decide) (by decide)
      obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
        (idx := 2453) (rd := .x1) (off := (2088064 : BitVec 21)) (target := lbl_bi_cmp_s) (by omega) hpc13 dec_2453
        (pc_jal_bwd (idx := 2453) (off := 2088064) (target := lbl_bi_cmp_s) (by decide) (by decide) (by decide) (by decide)) (by decide)
      have hm14_s : s14.mem = s.mem :=
        hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4_s)))))))))
      have hregs14 : FPRegs al.bl.lay s14 := FPRegs.of_sregs (fun r hr =>
        have hnr : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x29 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        (hr14 r hnr.1).trans ((hr13 r hnr.2.2.2.2.2.2.1).trans ((hr12 r hnr.2.2.2.2.2.1).trans
          ((hr11 r hnr.2.2.2.1).trans ((hr10 r hnr.2.2.2.2.1).trans ((hr9 r hnr.2.2.1).trans
            ((hr8 r hnr.2.2.2.2.2.2.2).trans ((hr7 r hnr.2.2.1).trans ((hr6 r hnr.2.2.1).trans
              ((hr5 r hnr.2.2.2.1).trans ((hr4 r).trans ((hr3 r hnr.2.2.1).trans (hr2 r hnr.2.1))))))))))))) hregs1
      have hx23_9 : s9.getReg .x23 = BitVec.ofNat 64 al.bl.lay.dBase := by
        rw [hr9 .x23 (by decide), hr8 .x23 (by decide), hr7 .x23 (by decide), hr6 .x23 (by decide),
            hr5 .x23 (by decide), hr4 .x23, hr3 .x23 (by decide), hr2 .x23 (by decide)]; exact hregs1.hx23
      have hx10_14 : s14.getReg .x10 = BitVec.ofNat 64 (al.bl.lay.dAddr (pos + (m' + 1))) := by
        rw [hr14 .x10 (by decide), hr13 .x10 (by decide), hr12 .x10 (by decide), hr11 .x10 (by decide),
            hx10_10, hx23_9, hx6_9, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by simp only [FPLayout.dAddr, FP_L_W]; omega)
      have hx11_14 : s14.getReg .x11 = BitVec.ofNat 64 (al.bl.lay.dAddr pos) := by
        rw [hr14 .x11 (by decide), hr13 .x11 (by decide), hx11_12,
            hr11 .x23 (by decide), hr10 .x23 (by decide), hx23_9, hx7_11, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by simp only [FPLayout.dAddr, FP_L_W])
      obtain ⟨s15, r15, hpc15, hm15, hr15, hx10_15⟩ := run_bi_cmp_s (regions := regions) (s := s14)
        (pa := al.bl.lay.dAddr (pos + (m' + 1))) (pb := al.bl.lay.dAddr pos) (L := 14) (ret := 2454)
        (al.bl.lay.dAddr_ok (by omega)).toRead (al.bl.lay.dAddr_ok (by omega)).toRead
        (by decide) (by decide) (by decide) hpc14 hx1_14 hx10_14 hx11_14
        (by rw [hr14 .x12 (by decide)]; simpa using hx12_13)
      have hregs15 : FPRegs al.bl.lay s15 := FPRegs.of_sregs (fun r hr => hr15 r
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs14
      have hm15_s : s15.mem = s.mem := hm15.trans hm14_s
      have hD_hi : getS s14 (al.bl.lay.dAddr (pos + (m' + 1))) 14 = D (pos + (m' + 1)) := by
        rw [getS_of_mem_eq hm14_s]; exact hD (pos + (m' + 1)) (by omega)
      have hD_lo : getS s14 (al.bl.lay.dAddr pos) 14 = D pos := by
        rw [getS_of_mem_eq hm14_s]; exact hD pos (by omega)
      rw [hD_hi, hD_lo] at hx10_15
      have hr_pre : GuardedRunsLe regions s s15 180 190 := by
        have ha := ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
          ((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)))
        have hb := ((((((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
          (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
          (((GuardedRunsLe.of_exact r12).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)))
        exact ((ha.thenDo hb).thenDo r15).mono (by decide) (by decide)
      by_cases hgt : D (pos + (m' + 1)) > D pos
      · -- D[pos + m' + 1] > D[pos]: x10 = 1#64, BGE x0, x10 NOT taken, decrement m, loop!
        have hx10_1 : s15.getReg .x10 = 1#64 := by
          rw [hx10_15, if_neg (by omega), if_pos hgt]
        obtain ⟨s16, r16, hpc16, hm16, hr16⟩ := step_br_ex (regions := regions) (s := s15)
          (idx := 2454) (target := 2455) (by omega) hpc15 dec_2454 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [getReg_x0, hx10_1, show (0#64 : BitVec 64).slt 1#64 = true by decide, hpc15]
              simp only [not_true_eq_false, ↓reduceIte]; rfl)
        have hregs16 : FPRegs al.bl.lay s16 := FPRegs.of_sregs (fun r _ => hr16 r) hregs15
        obtain ⟨s17, r17, hpc17, hm17, hx28_17, hr17⟩ := call_as18_get_base al hk1 (idx := 2455) (by omega) hpc16 dec_2455
          (pc_jal_bwd (idx := 2455) (off := 2095032) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs16
        have hregs17 := fpRegs_of_as18_get_base hr17 hregs16
        obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_ld_ex (regions := regions) (s := s17)
          (idx := 2456) (rd := .x5) (addr := al.as18Base + 64) (by omega) hpc17 dec_2456
          (by rw [hx28_17, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
          hw_m.toRead.1 hw_m.toRead.2.1 hw_m.toRead.2.2 (by decide)
        have hx5_18_val : s18.getReg .x5 = BitVec.ofNat 64 (m' + 2) := by
          rw [hx5_18, rdW_of_mem_eq (hm17.trans (hm16.trans hm15_s))]; exact hm_w
        obtain ⟨s19, r19, hpc19, hm19, hx5_19, hr19⟩ := step_addi_neg1_ex (regions := regions) (s := s18)
          (idx := 2457) (rd := .x5) (rs1 := .x5) (a := m' + 2) (by omega) hpc18 dec_2457 hx5_18_val
          (by omega) (by omega) (by decide)
        obtain ⟨s20, r20, hpc20, hwr20, hfr20, hr20⟩ := step_sd_ex (regions := regions) (s := s19)
          (idx := 2458) (addr := al.as18Base + 64) (by omega) hpc19 dec_2458
          (by rw [hr19 .x28 (by decide), hr18 .x28 (by decide), hx28_17,
                  show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
          hw_m.1 hw_m.2.1 hw_m.2.2
        obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_j_ex (regions := regions) (s := s20)
          (idx := 2459) (target := 2440) (off := (2097076 : BitVec 21)) (by omega) hpc20 dec_2459
          (pc_jal_bwd (idx := 2459) (off := 2097076) (target := 2440) (by decide) (by decide) (by decide) (by decide))
        have hregs21 : FPRegs al.bl.lay s21 := FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hr21 r).trans ((hr20 r).trans ((hr19 r hnr).trans (hr18 r hnr)))) hregs17
        have hmem_s_21 : MemExcept s s21 (OrTrimMod al) := by
          intro a ha hnot
          rw [rdW_of_mem_eq hm21, hfr20 a ha (fun heq => hnot (by subst heq; rfl)),
              rdW_of_mem_eq (hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15_s))))]
        obtain ⟨sf, rf, hpcf, hregsf, hmemf, hmf⟩ := ih s21 (by omega) (by omega) hpc21 hregs21
          (by rw [hmem_s_21 _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
                (by unfold OrTrimMod OFF_AS18_POS OFF_AS18_M; omega)]; exact hpos)
          (by rw [rdW_of_mem_eq hm21, show al.as18Base + OFF_AS18_M = al.as18Base + 64 from rfl, hwr20, hx5_19]; rfl)
          (fun j hj => by
            have hd_end := or_dAddr_end_le_sbEnd al.bl.lay hj
            rw [getS_of_rdW_eq (fun t ht => hmem_s_21 _
              (by simp only [BkzLayout.bkzEnd, BkzLayout.bkzBase, FP_L_W, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hd_end ht ⊢; omega)
              (by unfold OrTrimMod AS18Layout.as18Base BkzLayout.bkzEnd BkzLayout.bkzBase OFF_AS18_M;
                  simp only [FP_L_W] at hd_end ht; omega))]
            exact hD j hj)
        have hr_body := (((((GuardedRunsLe.of_exact r16).thenDo r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo
          (GuardedRunsLe.of_exact r19)).thenDo ((GuardedRunsLe.of_exact r20).thenDo (GuardedRunsLe.of_exact r21)))
        refine ⟨sf, ((hr_pre.thenDo hr_body).thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
          hmem_s_21.trans hmemf, ?_⟩
        rw [hmf]; conv_rhs => unfold oracleTrim
        rw [if_pos hgt]
      · -- D[pos + m' + 1] ≤ D[pos]: x10 ∈ {-1, 0}, BGE x0, x10 TAKEN -> 2460 (or_trim_done)!
        have hslt_f : (0#64 : BitVec 64).slt (s15.getReg .x10) = false := by
          rw [hx10_15]
          by_cases hlt : D (pos + (m' + 1)) < D pos
          · rw [if_pos hlt]; decide
          · rw [if_neg hlt, if_neg hgt]; decide
        obtain ⟨s16, r16, hpc16, hm16, hr16⟩ := step_br_ex (regions := regions) (s := s15)
          (idx := 2454) (target := 2460) (by omega) hpc15 dec_2454 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_f, hpc15]
              simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
              exact congrArg s15.setPC (pc_branch_fwd (idx := 2454) (off := 24) (target := 2460) (by decide) (by decide)))
        have hmem16 : s16.mem = s.mem := hm16.trans hm15_s
        refine ⟨s16, (hr_pre.thenDo (GuardedRunsLe.of_exact r16)).mono (by omega) (by omega),
          hpc16, FPRegs.of_sregs (fun r _ => hr16 r) hregs15, MemExcept.of_mem_eq hmem16 _, ?_⟩
        rw [rdW_of_mem_eq hmem16, hm_w]; unfold oracleTrim; rw [if_neg hgt]

-- =====================================================================
-- 4. `or_dmax_lp` (`2484..2515`): Compute `D_max` into `CENTER`
-- =====================================================================

theorem or_dmax_lp_spec {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {D : Nat → Int} {pos m : Nat} (hk1 : 1 ≤ k) (hstop : pos + m ≤ k) (hm : m ≤ AS18_BETA) :
    ∀ (rem u : Nat) (s : State) (acc : Int),
      u + rem = m →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_dmax_lp) →
      FPRegs al.bl.lay s →
      rdW s (al.as18Base + OFF_AS18_POS) = BitVec.ofNat 64 pos →
      rdW s (al.as18Base + OFF_AS18_M) = BitVec.ofNat 64 m →
      rdW s (al.as18Base + OFF_AS18_U) = BitVec.ofNat 64 u →
      getS s al.centerAddr FP_L_W = acc →
      (∀ j < k, getS s (al.bl.lay.dAddr j) FP_L_W = D j) →
      ∃ sf : State, GuardedRunsLe regions s sf (15 + rem * 350) (18 + rem * 380) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_dmax_done) ∧
        FPRegs al.bl.lay sf ∧
        MemExcept s sf (OrDMaxMod al) ∧
        getS sf al.centerAddr FP_L_W =
          (Finset.range rem).fold max acc (fun t => D (pos + (u + t))) := by
  have hkN := al.bl.lay.hkN
  have hlt_as18 := al.has18_lt
  have hm44 : m ≤ 44 := hm
  have hw_pos := (al.hdr_word_ok (w := 7) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_m := (al.hdr_word_ok (w := 8) (by unfold AS18_HDR_WORDS; omega)).toRead
  have hw_u := al.hdr_word_ok (w := 12) (by unfold AS18_HDR_WORDS; omega)
  have hbuf_ctr := al.center_ok
  intro rem
  induction rem with
  | zero =>
    intro u s acc hum hpc hregs _ hm_w hu_w hctr _
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2484) (by omega) hpc dec_2484
      (pc_jal_bwd (idx := 2484) (off := 2094916) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2485) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc1 dec_2485
      (by rw [hx28_1, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 2486) (rd := .x6) (addr := al.as18Base + 64) (by omega) hpc2 dec_2486
      (by rw [hr2 .x28 (by decide), hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 2487) (target := 2516) (by omega) hpc3 dec_2487 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2, rdW_of_mem_eq hm1, show al.as18Base + 96 = al.as18Base + OFF_AS18_U from rfl, hu_w,
              hx6_3, rdW_of_mem_eq (hm2.trans hm1), show al.as18Base + 64 = al.as18Base + OFF_AS18_M from rfl, hm_w,
              bv64_slt_false_of_ge (by omega) (by omega), hpc3]
          simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
          exact congrArg s3.setPC (pc_branch_fwd (idx := 2487) (off := 116) (target := 2516) (by decide) (by decide)))
    have hmem4 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs al.bl.lay s4 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr4 r).trans ((hr3 r hnr.2).trans (hr2 r hnr.1))) hregs1
    exact ⟨s4, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by decide) (by decide),
      hpc4, hregs4, MemExcept.of_mem_eq hmem4 _, by simp [getS_of_mem_eq hmem4, hctr]⟩
  | succ rem ih =>
    intro u s acc hum hpc hregs hpos hm_w hu_w hctr hD
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2484) (by omega) hpc dec_2484
      (pc_jal_bwd (idx := 2484) (off := 2094916) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
    have hregs1 := fpRegs_of_as18_get_base hr1 hregs
    obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 2485) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc1 dec_2485
      (by rw [hx28_1, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
    have hx5_2_val : s2.getReg .x5 = BitVec.ofNat 64 u := by rw [hx5_2, rdW_of_mem_eq hm1]; exact hu_w
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 2486) (rd := .x6) (addr := al.as18Base + 64) (by omega) hpc2 dec_2486
      (by rw [hr2 .x28 (by decide), hx28_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hw_m.1 hw_m.2.1 hw_m.2.2 (by decide)
    have hx6_3_val : s3.getReg .x6 = BitVec.ofNat 64 m := by rw [hx6_3, rdW_of_mem_eq (hm2.trans hm1)]; exact hm_w
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_br_ex (regions := regions) (s := s3)
      (idx := 2487) (target := 2488) (by omega) hpc3 dec_2487 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [hr3 .x5 (by decide), hx5_2_val, hx6_3_val, bv64_slt_true_of_lt (by omega) (by omega), hpc3]
          simp [pc_add4])
    have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1))
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 u := (hr4 .x5).trans ((hr3 .x5 (by decide)).trans hx5_2_val)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    -- 2488..2497: bi_cmp_s(&D[pos + u], CENTER, 14) -> ret 2498
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 2488) (rd := .x7) (addr := al.as18Base + 56) (by omega) hpc4 dec_2488
      (by rw [hx28_4, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hw_pos.1 hw_pos.2.1 hw_pos.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_add_bv_ex (regions := regions) (s := s5)
      (idx := 2489) (rd := .x5) (rs1 := .x7) (rs2 := .x5) (by omega) hpc5 dec_2489 (by decide)
    have hx5_6_val : s6.getReg .x5 = BitVec.ofNat 64 (pos + u) := by
      rw [hx5_6, hx7_5, rdW_of_mem_eq hm4_s, show al.as18Base + 56 = al.as18Base + OFF_AS18_POS from rfl, hpos,
          hr5 .x5 (by decide), hx5_4, ← BitVec.ofNat_add]
    obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_addi_nat_ex (regions := regions) (s := s6)
      (idx := 2490) (rd := .x6) (rs1 := .x0) (a := 0) (off := 112) (by omega) hpc6 dec_2490 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_mul_nat_ex (regions := regions) (s := s7)
      (idx := 2491) (rd := .x5) (rs1 := .x5) (rs2 := .x6) (a := pos + u) (b := 112)
      (by omega) hpc7 dec_2491 ((hr7 .x5 (by decide)).trans hx5_6_val) (by simpa using hx6_7) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_add_bv_ex (regions := regions) (s := s8)
      (idx := 2492) (rd := .x10) (rs1 := .x23) (rs2 := .x5) (by omega) hpc8 dec_2492 (by decide)
    have hx28_9 : s9.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans
        ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans hx28_4))))
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_lui1_addi_add_ex (regions := regions) (s := s9)
      (idx := 2493) (base := al.as18Base) (imm := OFF_AS18_CENTER) (rd := .x11)
      (by omega) (by decide) (by decide) (by decide) (by decide) hpc9 hx28_9 dec_2493 dec_2494 dec_2495
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_addi_nat_ex (regions := regions) (s := s10)
      (idx := 2496) (rd := .x12) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc10 dec_2496 (getReg_x0 _)
      (by decide) (by decide) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (s := s11)
      (idx := 2497) (rd := .x1) (off := (2087888 : BitVec 21)) (target := lbl_bi_cmp_s) (by omega) hpc11 dec_2497
      (pc_jal_bwd (idx := 2497) (off := 2087888) (target := lbl_bi_cmp_s) (by decide) (by decide) (by decide) (by decide)) (by decide)
    have hm12_s : s12.mem = s.mem :=
      hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4_s)))))))
    have hregs12 : FPRegs al.bl.lay s12 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr12 r hnr.1).trans ((hr11 r hnr.2.2.2.2.2.2).trans ((hr10 r hnr.2.2.2.2.2.1).trans
        ((hr9 r hnr.2.2.2.2.1).trans ((hr8 r hnr.2.1).trans ((hr7 r hnr.2.2.1).trans
          ((hr6 r hnr.2.1).trans ((hr5 r hnr.2.2.2.1).trans ((hr4 r).trans
            ((hr3 r hnr.2.2.1).trans (hr2 r hnr.2.1))))))))))) hregs1
    have hx10_12 : s12.getReg .x10 = BitVec.ofNat 64 (al.bl.lay.dAddr (pos + u)) := by
      have hx23_8 : s8.getReg .x23 = BitVec.ofNat 64 al.bl.lay.dBase := by
        rw [hr8 .x23 (by decide), hr7 .x23 (by decide), hr6 .x23 (by decide), hr5 .x23 (by decide),
            hr4 .x23, hr3 .x23 (by decide), hr2 .x23 (by decide)]; exact hregs1.hx23
      rw [hr12 .x10 (by decide), hr11 .x10 (by decide), hr10 .x10 (by decide), hx10_9, hx23_8, hx5_8, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by simp only [FPLayout.dAddr, FP_L_W])
    obtain ⟨s13, r13, hpc13, hm13, hr13, hx10_13⟩ := run_bi_cmp_s (regions := regions) (s := s12)
      (pa := al.bl.lay.dAddr (pos + u)) (pb := al.centerAddr) (L := 14) (ret := 2498)
      (al.bl.lay.dAddr_ok (by omega)).toRead hbuf_ctr.toRead
      (by decide) (by decide) (by decide) hpc12 hx1_12 hx10_12
      (by rw [hr12 .x11 (by decide), hr11 .x11 (by decide), hx11_10]; rfl)
      (by rw [hr12 .x12 (by decide)]; simpa using hx12_11)
    have hregs13 : FPRegs al.bl.lay s13 := FPRegs.of_sregs (fun r hr => hr13 r
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs12
    have hm13_s : s13.mem = s.mem := hm13.trans hm12_s
    rw [getS_of_mem_eq hm12_s, getS_of_mem_eq hm12_s, show (14 : Nat) = FP_L_W from rfl, hD (pos + u) (by omega), hctr] at hx10_13
    have hr_pre : GuardedRunsLe regions s s13 185 200 := by
      have ha := ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
        (((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)))
      have hb := (((((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10).thenDo
        (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12))
      exact ((ha.thenDo hb).thenDo r13).mono (by decide) (by decide)
    -- Join at 2511 (or_dmax_next) with CENTER = max acc (D (pos + u))
    have hjoin : ∃ sJ : State, GuardedRunsLe regions s13 sJ 145 160 ∧
        sJ.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_dmax_next) ∧
        FPRegs al.bl.lay sJ ∧
        MemExcept s13 sJ (fun a => InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W)) ∧
        getS sJ al.centerAddr FP_L_W = max acc (D (pos + u)) := by
      by_cases hgt : acc < D (pos + u)
      · have hx10_1 : s13.getReg .x10 = 1#64 := by rw [hx10_13, if_neg (by omega), if_pos hgt]
        obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_br_ex (regions := regions) (s := s13)
          (idx := 2498) (target := 2499) (by omega) hpc13 dec_2498 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [getReg_x0, hx10_1, hpc13]; simp [pc_add4])
        have hregs14 : FPRegs al.bl.lay s14 := FPRegs.of_sregs (fun r _ => hr14 r) hregs13
        obtain ⟨s15, r15, hpc15, hm15, hx28_15, hr15⟩ := call_as18_get_base al hk1 (idx := 2499) (by omega) hpc14 dec_2499
          (pc_jal_bwd (idx := 2499) (off := 2094856) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs14
        have hregs15 := fpRegs_of_as18_get_base hr15 hregs14
        obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_ld_ex (regions := regions) (s := s15)
          (idx := 2500) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc15 dec_2500
          (by rw [hx28_15, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
          hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
        obtain ⟨s17, r17, hpc17, hm17, hx7_17, hr17⟩ := step_ld_ex (regions := regions) (s := s16)
          (idx := 2501) (rd := .x7) (addr := al.as18Base + 56) (by omega) hpc16 dec_2501
          (by rw [hr16 .x28 (by decide), hx28_15, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
          hw_pos.1 hw_pos.2.1 hw_pos.2.2 (by decide)
        obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_add_bv_ex (regions := regions) (s := s17)
          (idx := 2502) (rd := .x5) (rs1 := .x7) (rs2 := .x5) (by omega) hpc17 dec_2502 (by decide)
        have hx5_18_val : s18.getReg .x5 = BitVec.ofNat 64 (pos + u) := by
          rw [hx5_18, hx7_17, rdW_of_mem_eq (hm16.trans (hm15.trans (hm14.trans hm13_s))),
              show al.as18Base + 56 = al.as18Base + OFF_AS18_POS from rfl, hpos,
              hr17 .x5 (by decide), hx5_16, rdW_of_mem_eq (hm15.trans (hm14.trans hm13_s)),
              show al.as18Base + 96 = al.as18Base + OFF_AS18_U from rfl, hu_w, ← BitVec.ofNat_add]
        obtain ⟨s19, r19, hpc19, hm19, hx6_19, hr19⟩ := step_addi_nat_ex (regions := regions) (s := s18)
          (idx := 2503) (rd := .x6) (rs1 := .x0) (a := 0) (off := 112) (by omega) hpc18 dec_2503 (getReg_x0 _)
          (by decide) (by decide) (by decide)
        obtain ⟨s20, r20, hpc20, hm20, hx5_20, hr20⟩ := step_mul_nat_ex (regions := regions) (s := s19)
          (idx := 2504) (rd := .x5) (rs1 := .x5) (rs2 := .x6) (a := pos + u) (b := 112)
          (by omega) hpc19 dec_2504 ((hr19 .x5 (by decide)).trans hx5_18_val) (by simpa using hx6_19) (by decide)
        obtain ⟨s21, r21, hpc21, hm21, hx11_21, hr21⟩ := step_add_bv_ex (regions := regions) (s := s20)
          (idx := 2505) (rd := .x11) (rs1 := .x23) (rs2 := .x5) (by omega) hpc20 dec_2505 (by decide)
        have hx28_21 : s21.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
          (hr21 .x28 (by decide)).trans ((hr20 .x28 (by decide)).trans ((hr19 .x28 (by decide)).trans
            ((hr18 .x28 (by decide)).trans ((hr17 .x28 (by decide)).trans ((hr16 .x28 (by decide)).trans hx28_15)))))
        obtain ⟨s22, r22, hpc22, hm22, hx10_22, hr22⟩ := step_lui1_addi_add_ex (regions := regions) (s := s21)
          (idx := 2506) (base := al.as18Base) (imm := OFF_AS18_CENTER) (rd := .x10)
          (by omega) (by decide) (by decide) (by decide) (by decide) hpc21 hx28_21 dec_2506 dec_2507 dec_2508
        obtain ⟨s23, r23, hpc23, hm23, hx12_23, hr23⟩ := step_addi_nat_ex (regions := regions) (s := s22)
          (idx := 2509) (rd := .x12) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc22 dec_2509 (getReg_x0 _)
          (by decide) (by decide) (by decide)
        obtain ⟨s24, r24, hpc24, hm24, hx1_24, hr24⟩ := step_jal_ex (regions := regions) (s := s23)
          (idx := 2510) (rd := .x1) (off := (2087508 : BitVec 21)) (target := lbl_bi_copy) (by omega) hpc23 dec_2510
          (pc_jal_bwd (idx := 2510) (off := 2087508) (target := lbl_bi_copy) (by decide) (by decide) (by decide) (by decide)) (by decide)
        have hm24_13 : s24.mem = s13.mem :=
          hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14)))))))))
        have hregs24 : FPRegs al.bl.lay s24 := FPRegs.of_sregs (fun r hr =>
          have hnr : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          (hr24 r hnr.1).trans ((hr23 r hnr.2.2.2.2.2.2).trans ((hr22 r hnr.2.2.2.2.1).trans
            ((hr21 r hnr.2.2.2.2.2.1).trans ((hr20 r hnr.2.1).trans ((hr19 r hnr.2.2.1).trans
              ((hr18 r hnr.2.1).trans ((hr17 r hnr.2.2.2.1).trans (hr16 r hnr.2.1))))))))) hregs15
        have hx11_24 : s24.getReg .x11 = BitVec.ofNat 64 (al.bl.lay.dAddr (pos + u)) := by
          have hx23_20 : s20.getReg .x23 = BitVec.ofNat 64 al.bl.lay.dBase := by
            rw [hr20 .x23 (by decide), hr19 .x23 (by decide), hr18 .x23 (by decide), hr17 .x23 (by decide),
                hr16 .x23 (by decide)]; exact hregs15.hx23
          rw [hr24 .x11 (by decide), hr23 .x11 (by decide), hr22 .x11 (by decide), hx11_21, hx23_20, hx5_20, ← BitVec.ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by simp only [FPLayout.dAddr, FP_L_W])
        have hd_end := or_dAddr_end_le_sbEnd al.bl.lay (show pos + u < k by omega)
        obtain ⟨s25, r25, hpc25, hr25, hmem25, hcp25⟩ := run_bi_copy_words (regions := regions) (s := s24)
          (dst := al.centerAddr) (src := al.bl.lay.dAddr (pos + u)) (L := 14) (ret := 2511)
          hbuf_ctr (al.bl.lay.dAddr_ok (by omega)).toRead
          (Or.inr (Or.inr (by simp only [AS18Layout.centerAddr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, OFF_AS18_CENTER, FP_L_W] at hd_end ⊢; omega)))
          (by decide) (by decide) hpc24 hx1_24
          (by rw [hr24 .x10 (by decide), hr23 .x10 (by decide), hx10_22]; rfl) hx11_24
          (by rw [hr24 .x12 (by decide)]; simpa using hx12_23)
        have hregs25 : FPRegs al.bl.lay s25 := FPRegs.of_sregs (fun r hr => hr25 r (by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs24
        have hctr25 : getS s25 al.centerAddr FP_L_W = max acc (D (pos + u)) := by
          have hU : getU s25 al.centerAddr 14 = getU s24 (al.bl.lay.dAddr (pos + u)) 14 := by
            unfold getU; exact Finset.sum_congr rfl fun j hj => by rw [hcp25 j (Finset.mem_range.mp hj)]
          rw [show FP_L_W = 14 from rfl, getS_eq_of_getU_eq hU, getS_of_mem_eq (hm24_13.trans hm13_s),
              show (14 : Nat) = FP_L_W from rfl, hD (pos + u) (by omega), max_eq_right hgt.le]
        have hr_a := (((((GuardedRunsLe.of_exact r14).thenDo r15).thenDo (GuardedRunsLe.of_exact r16)).thenDo
          (GuardedRunsLe.of_exact r17)).thenDo ((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19)))
        have hr_b := (((((GuardedRunsLe.of_exact r20).thenDo (GuardedRunsLe.of_exact r21)).thenDo r22).thenDo
          (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24))
        exact ⟨s25, ((hr_a.thenDo hr_b).thenDo r25).mono (by decide) (by decide), hpc25, hregs25,
          (MemExcept.of_mem_eq hm24_13 _).trans (MemExcept.of_memOnlyIn_range hmem25), hctr25⟩
      · have hslt_f : (0#64 : BitVec 64).slt (s13.getReg .x10) = false := by
          rw [hx10_13]
          by_cases hlt : D (pos + u) < acc
          · rw [if_pos hlt]; decide
          · rw [if_neg hlt, if_neg hgt]; decide
        obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_br_ex (regions := regions) (s := s13)
          (idx := 2498) (target := 2511) (by omega) hpc13 dec_2498 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_f, hpc13]
              simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
              exact congrArg s13.setPC (pc_branch_fwd (idx := 2498) (off := 52) (target := 2511) (by decide) (by decide)))
        exact ⟨s14, (GuardedRunsLe.of_exact r14).mono (by decide) (by decide), hpc14,
          FPRegs.of_sregs (fun r _ => hr14 r) hregs13, MemExcept.of_mem_eq hm14 _,
          by rw [getS_of_mem_eq (hm14.trans hm13_s), hctr, max_eq_left (by omega)]⟩
    -- 2511..2515: u += 1; J 2484
    obtain ⟨sJ, rJ, hpcJ, hregsJ, hmemJ, hctrJ⟩ := hjoin
    have hmem_s_J : MemExcept s sJ (fun a => InRange a al.centerAddr (al.centerAddr + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm13_s _).trans hmemJ
    obtain ⟨s26, r26, hpc26, hm26, hx28_26, hr26⟩ := call_as18_get_base al hk1 (idx := 2511) (by omega) hpcJ dec_2511
      (pc_jal_bwd (idx := 2511) (off := 2094808) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregsJ
    have hregs26 := fpRegs_of_as18_get_base hr26 hregsJ
    obtain ⟨s27, r27, hpc27, hm27, hx5_27, hr27⟩ := step_ld_ex (regions := regions) (s := s26)
      (idx := 2512) (rd := .x5) (addr := al.as18Base + 96) (by omega) hpc26 dec_2512
      (by rw [hx28_26, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      hw_u.toRead.1 hw_u.toRead.2.1 hw_u.toRead.2.2 (by decide)
    have hx5_27_val : s27.getReg .x5 = BitVec.ofNat 64 u := by
      rw [hx5_27, rdW_of_mem_eq hm26,
          hmem_s_J _ (by simp only [AS18Layout.as18Base, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by simp only [InRange, AS18Layout.centerAddr, OFF_AS18_CENTER]; omega)]
      exact hu_w
    obtain ⟨s28, r28, hpc28, hm28, hx5_28, hr28⟩ := step_addi_nat_ex (regions := regions) (s := s27)
      (idx := 2513) (rd := .x5) (rs1 := .x5) (a := u) (off := 1) (by omega) hpc27 dec_2513 hx5_27_val
      (by decide) (by decide) (by decide)
    obtain ⟨s29, r29, hpc29, hwr29, hfr29, hr29⟩ := step_sd_ex (regions := regions) (s := s28)
      (idx := 2514) (addr := al.as18Base + 96) (by omega) hpc28 dec_2514
      (by rw [hr28 .x28 (by decide), hr27 .x28 (by decide), hx28_26,
              show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      hw_u.1 hw_u.2.1 hw_u.2.2
    obtain ⟨s30, r30, hpc30, hm30, hr30⟩ := step_j_ex (regions := regions) (s := s29)
      (idx := 2515) (target := 2484) (off := (2097028 : BitVec 21)) (by omega) hpc29 dec_2515
      (pc_jal_bwd (idx := 2515) (off := 2097028) (target := 2484) (by decide) (by decide) (by decide) (by decide))
    have hregs30 : FPRegs al.bl.lay s30 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr30 r).trans ((hr29 r).trans ((hr28 r hnr).trans (hr27 r hnr)))) hregs26
    have hmem_s_30 : MemExcept s s30 (OrDMaxMod al) := by
      intro a ha hnot
      rw [rdW_of_mem_eq hm30, hfr29 a ha (fun heq => hnot (Or.inl (by subst heq; rfl))),
          rdW_of_mem_eq (hm28.trans (hm27.trans hm26)),
          hmem_s_J a ha (fun hr => hnot (Or.inr hr))]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hctrf⟩ := ih (u + 1) s30 (max acc (D (pos + u)))
      (by omega) hpc30 hregs30
      (by rw [hmem_s_30 _ (by simp only [AS18Layout.as18Base, OFF_AS18_POS, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by rintro (h|h) <;> simp only [InRange, AS18Layout.centerAddr, OFF_AS18_POS, OFF_AS18_U, OFF_AS18_CENTER] at h <;> omega)]; exact hpos)
      (by rw [hmem_s_30 _ (by simp only [AS18Layout.as18Base, OFF_AS18_M, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by rintro (h|h) <;> simp only [InRange, AS18Layout.centerAddr, OFF_AS18_M, OFF_AS18_U, OFF_AS18_CENTER] at h <;> omega)]; exact hm_w)
      (by rw [rdW_of_mem_eq hm30, show al.as18Base + OFF_AS18_U = al.as18Base + 96 from rfl, hwr29, hx5_28])
      (by rw [getS_of_mem_eq hm30, getS_of_rdW_eq (fun j hj => hfr29 _
            (by simp only [AS18Layout.centerAddr, AS18Layout.as18Base, OFF_AS18_CENTER, FP_L_W, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hj ⊢; omega)
            (by simp only [AS18Layout.centerAddr, OFF_AS18_CENTER] at hj ⊢; omega)),
          getS_of_mem_eq (hm28.trans (hm27.trans hm26)), hctrJ])
      (fun j hj => by
        have hd_end := or_dAddr_end_le_sbEnd al.bl.lay hj
        rw [getS_of_rdW_eq (fun t ht => hmem_s_30 _
          (by simp only [BkzLayout.bkzEnd, BkzLayout.bkzBase, FP_L_W, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hd_end ht ⊢; omega)
          (by rintro (h|h) <;> simp only [InRange, AS18Layout.centerAddr, AS18Layout.as18Base, BkzLayout.bkzEnd, BkzLayout.bkzBase, OFF_AS18_U, OFF_AS18_CENTER, FP_L_W] at h hd_end ht ⊢ <;> omega))]
        exact hD j hj)
    have hr_tail := ((((r26.thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30))
    refine ⟨sf, (((hr_pre.thenDo rJ).thenDo hr_tail).thenDo rf).mono (by omega) (by omega),
      hpcf, hregsf, hmem_s_30.trans hmemf, ?_⟩
    rw [hctrf]
    have hfold : (Finset.range (rem + 1)).fold max acc (fun t => D (pos + (u + t))) =
        (Finset.range rem).fold max (max acc (D (pos + u))) (fun t => D (pos + (u + 1 + t))) := by
      have hrange : Finset.range (rem + 1) = insert 0 ((Finset.range rem).image (· + 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hx
          rcases x with _ | x'
          · exact Or.inl rfl
          · exact Or.inr ⟨x', by omega, rfl⟩
        · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega
      rw [hrange, Finset.fold_insert (by simp), Finset.fold_image (fun _ _ _ _ h => by omega)]
      have hcomm : ∀ (S : Finset Nat) (b c : Int) (f : Nat → Int),
          S.fold max (max b c) f = max c (S.fold max b f) := by
        intro S b c f
        induction S using Finset.induction_on with
        | empty => simp [max_comm]
        | insert a s ha ih =>
          rw [Finset.fold_insert ha, Finset.fold_insert ha, ih]
          simp only [max_left_comm]
      rw [hcomm, max_comm, Nat.add_zero]
      rw [show ((fun t => D (pos + (u + t))) ∘ fun x => x + 1) = (fun t => D (pos + (u + 1 + t))) from
            funext fun t => congrArg D (by simp only [Function.comp_apply]; rw [Nat.add_assoc u 1 t, Nat.add_comm 1 t]),
          max_comm]
    exact hfold.symm

-- =====================================================================
-- 5. `or_init_pi` (`2516..2560`): Compute `pi_over_s2_0` via `bi_div_u`
-- =====================================================================

theorem or_init_pi_spec {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL)
    {dmax : Int} (hk1 : 1 ≤ k) (hdmax_pos : 0 < dmax) (hdmax_lt : dmax < (2 : Int) ^ 640)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_dmax_done))
    (hregs : FPRegs al.bl.lay s)
    (hctr : getS s al.centerAddr FP_L_W = dmax) :
    ∃ sf : State, GuardedRunsLe regions s sf 310000 315000 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_lad_lp) ∧
      FPRegs al.bl.lay sf ∧
      MemExcept s sf (OrInitPiMod al) ∧
      getU sf al.piOverS2Addr 4 = oracleInitPi dmax % 2 ^ 256 ∧
      rdW sf (al.as18Base + OFF_AS18_LADDER) = BitVec.ofNat 64 0 := by
  have hlt_as18 := al.has18_lt
  have hsb_le := or_sb_le_base al
  have hbuf_ctr := al.center_ok
  have hbuf_t1 := al.tmp1_ok
  have hbuf_t2 := al.tmp2_ok
  have hbuf_pi := al.piOverS2_ok
  have hw_lad := al.hdr_word_ok (w := 3) (by unfold AS18_HDR_WORDS; omega)
  -- 2516..2521: bi_zero(TMP2, 14) -> ret 2522
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2516) (by omega) hpc dec_2516
    (pc_jal_bwd (idx := 2516) (off := 2094788) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
  have hregs1 := fpRegs_of_as18_get_base hr1 hregs
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_lui1_addi_add_ex (regions := regions) (s := s1)
    (idx := 2517) (base := al.as18Base) (imm := OFF_AS18_TMP2) (rd := .x10)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc1 hx28_1 dec_2517 dec_2518 dec_2519
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
    (idx := 2520) (rd := .x11) (rs1 := .x0) (a := 0) (off := 14) (by omega) hpc2 dec_2520 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx1_4, hr4⟩ := step_jal_ex (regions := regions) (s := s3)
    (idx := 2521) (rd := .x1) (off := (2087432 : BitVec 21)) (target := lbl_bi_zero) (by omega) hpc3 dec_2521
    (pc_jal_bwd (idx := 2521) (off := 2087432) (target := lbl_bi_zero) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hregs4 : FPRegs al.bl.lay s4 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr4 r hnr.1).trans ((hr3 r hnr.2.2).trans (hr2 r hnr.2.1))) hregs1
  obtain ⟨s5, r5, hpc5, hr5, hmem5, ht2_z5⟩ := run_bi_zero (regions := regions) (s := s4)
    (dst := al.tmp2Addr) (L := 14) (ret := 2522) (hbuf_t2.sub (off := 0) (n := 14) (by decide))
    (by decide) (by decide) hpc4 hx1_4
    (by rw [hr4 .x10 (by decide), hr3 .x10 (by decide), hx10_2]; rfl)
    (by rw [hr4 .x11 (by decide)]; simpa using hx11_3)
  have hregs5 : FPRegs al.bl.lay s5 := FPRegs.of_sregs (fun r hr => hr5 r (by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs4
  -- 2522..2534: store AS18_PI81_W64 at TMP2[8]
  obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := call_as18_get_base al hk1 (idx := 2522) (by omega) hpc5 dec_2522
    (pc_jal_bwd (idx := 2522) (off := 2094764) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs5
  have hregs6 := fpRegs_of_as18_get_base hr6 hregs5
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_alu_ex (regions := regions) (s := s6)
    (idx := 2523) (rd := .x5) (val := BitVec.ofNat 64 (40669 * 4096)) (by omega) hpc6 dec_2523 rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rfl) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_addi_imm_or (regions := regions) (s := s7)
    (idx := 2524) (rd := .x5) (rs1 := .x5) (imm := 488) (by omega) hpc7 dec_2524 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_slli_bv_or (regions := regions) (s := s8)
    (idx := 2525) (rd := .x5) (rs1 := .x5) (sh := 32) (by omega) hpc8 dec_2525 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_alu_ex (regions := regions) (s := s9)
    (idx := 2526) (rd := .x6) (val := BitVec.ofNat 64 (421010 * 4096)) (by omega) hpc9 dec_2526 rfl
    (by simp) (by simp) ⟨by simp, by simp, by simp⟩ (by dsimp only [execInstrBr]; rfl) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_addi_imm_or (regions := regions) (s := s10)
    (idx := 2527) (rd := .x6) (rs1 := .x6) (imm := 3968) (by omega) hpc10 dec_2527 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx6_12, hr12⟩ := step_slli_bv_or (regions := regions) (s := s11)
    (idx := 2528) (rd := .x6) (rs1 := .x6) (sh := 32) (by omega) hpc11 dec_2528 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx6_13, hr13⟩ := step_srli_bv_or (regions := regions) (s := s12)
    (idx := 2529) (rd := .x6) (rs1 := .x6) (sh := 32) (by omega) hpc12 dec_2529 (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_or_bv_or (regions := regions) (s := s13)
    (idx := 2530) (rd := .x5) (rs1 := .x5) (rs2 := .x6) (by omega) hpc13 dec_2530 (by decide)
  have hx5_14_val : s14.getReg .x5 = BitVec.ofNat 64 AS18_PI81_W64 := by
    rw [hx5_14, hr13 .x5 (by decide), hr12 .x5 (by decide), hr11 .x5 (by decide), hr10 .x5 (by decide),
        hx5_9, hx5_8, hx5_7, hx6_13, hx6_12, hx6_11, hx6_10]
    decide
  have hx28_14 : s14.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr14 .x28 (by decide)).trans ((hr13 .x28 (by decide)).trans ((hr12 .x28 (by decide)).trans
      ((hr11 .x28 (by decide)).trans ((hr10 .x28 (by decide)).trans ((hr9 .x28 (by decide)).trans
        ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans hx28_6)))))))
  obtain ⟨s15, r15, hpc15, hm15, hx7_15, hr15⟩ := step_lui1_addi_add_ex (regions := regions) (s := s14)
    (idx := 2531) (base := al.as18Base) (imm := 2352) (rd := .x7)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc14 hx28_14 dec_2531 dec_2532 dec_2533
  have hw_t2_8 := hbuf_t2.word (i := 8) (by decide)
  have ht2_8_eq : al.as18Base + 2352 = al.tmp2Addr + 8 * 8 := by
    simp only [AS18Layout.tmp2Addr, OFF_AS18_TMP2]
  obtain ⟨s16, r16, hpc16, hwr16, hfr16, hr16⟩ := step_sd_ex (regions := regions) (s := s15)
    (idx := 2534) (addr := al.tmp2Addr + 8 * 8) (by omega) hpc15 dec_2534
    (by rw [hx7_15, sext12_zero, BitVec.add_zero, ht2_8_eq])
    hw_t2_8.1 hw_t2_8.2.1 hw_t2_8.2.2
  have hm15_5 : s15.mem = s5.mem :=
    hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans hm6))))))))
  have hx28_16 : s16.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr16 .x28).trans ((hr15 .x28 (by decide)).trans hx28_14)
  have hregs16 : FPRegs al.bl.lay s16 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr16 r).trans ((hr15 r hnr.2.2).trans ((hr14 r hnr.1).trans ((hr13 r hnr.2.1).trans
      ((hr12 r hnr.2.1).trans ((hr11 r hnr.2.1).trans ((hr10 r hnr.2.1).trans
        ((hr9 r hnr.1).trans ((hr8 r hnr.1).trans (hr7 r hnr.1)))))))))) hregs6
  -- TMP2[0..9] = AS18_PI81_W64 * 2^512
  have ht2_num : getU s16 al.tmp2Addr 10 = AS18_PI81_W64 * 2 ^ 512 := by
    have hz_w : ∀ j < 10, rdW s5 (al.tmp2Addr + 8 * j) = 0#64 := fun j hj =>
      (getU_eq_zero_iff (s := s5) (ptr := al.tmp2Addr) (L := 14)).mp ht2_z5 j (by omega)
    unfold getU
    rw [Finset.sum_eq_single 8]
    · rw [hwr16, hr15 .x5 (by decide), hx5_14_val, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold AS18_PI81_W64 AS18_PI81_HI AS18_PI81_LO; decide)]
    · intro j hj hne
      have hj10 : j < 10 := Finset.mem_range.mp hj
      rw [hfr16 _ (by simp only [AS18Layout.tmp2Addr, AS18Layout.as18Base, OFF_AS18_TMP2, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 ⊢; omega)
            (by omega), rdW_of_mem_eq hm15_5, hz_w j hj10]
      simp
    · intro h8; exact absurd (Finset.mem_range.mpr (by decide)) h8
  -- 2535..2550: call bi_div_u(TMP1, TMP2+10*8, TMP2, CENTER, M=10, L=10, sb=x21) -> ret 2551
  obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_lui1_addi_add_ex (regions := regions) (s := s16)
    (idx := 2535) (base := al.as18Base) (imm := OFF_AS18_TMP1) (rd := .x10)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc16 hx28_16 dec_2535 dec_2536 dec_2537
  obtain ⟨s18, r18, hpc18, hm18, hx11_18, hr18⟩ := step_lui1_addi_add_ex (regions := regions) (s := s17)
    (idx := 2538) (base := al.as18Base) (imm := 2368) (rd := .x11)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc17 ((hr17 .x28 (by decide)).trans hx28_16) dec_2538 dec_2539 dec_2540
  obtain ⟨s19, r19, hpc19, hm19, hx12_19, hr19⟩ := step_lui1_addi_add_ex (regions := regions) (s := s18)
    (idx := 2541) (base := al.as18Base) (imm := OFF_AS18_TMP2) (rd := .x12)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc18 ((hr18 .x28 (by decide)).trans ((hr17 .x28 (by decide)).trans hx28_16)) dec_2541 dec_2542 dec_2543
  obtain ⟨s20, r20, hpc20, hm20, hx13_20, hr20⟩ := step_lui1_addi_add_ex (regions := regions) (s := s19)
    (idx := 2544) (base := al.as18Base) (imm := OFF_AS18_CENTER) (rd := .x13)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc19
    ((hr19 .x28 (by decide)).trans ((hr18 .x28 (by decide)).trans ((hr17 .x28 (by decide)).trans hx28_16))) dec_2544 dec_2545 dec_2546
  obtain ⟨s21, r21, hpc21, hm21, hx14_21, hr21⟩ := step_addi_nat_ex (regions := regions) (s := s20)
    (idx := 2547) (rd := .x14) (rs1 := .x0) (a := 0) (off := 10) (by omega) hpc20 dec_2547 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx15_22, hr22⟩ := step_addi_nat_ex (regions := regions) (s := s21)
    (idx := 2548) (rd := .x15) (rs1 := .x0) (a := 0) (off := 10) (by omega) hpc21 dec_2548 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s23, r23, hpc23, hm23, hx16_23, hr23⟩ := step_addi_imm_or (regions := regions) (s := s22)
    (idx := 2549) (rd := .x16) (rs1 := .x21) (imm := 0) (by omega) hpc22 dec_2549 (by decide)
  obtain ⟨s24, r24, hpc24, hm24, hx1_24, hr24⟩ := step_jal_ex (regions := regions) (s := s23)
    (idx := 2550) (rd := .x1) (off := (2088300 : BitVec 21)) (target := lbl_bi_div_u) (by omega) hpc23 dec_2550
    (pc_jal_bwd (idx := 2550) (off := 2088300) (target := lbl_bi_div_u) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm24_16 : s24.mem = s16.mem :=
    hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17))))))
  have hregs24 : FPRegs al.bl.lay s24 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr24 r hnr.1).trans ((hr23 r hnr.2.2.2.2.2.2.2).trans ((hr22 r hnr.2.2.2.2.2.2.1).trans
      ((hr21 r hnr.2.2.2.2.2.1).trans ((hr20 r hnr.2.2.2.2.1).trans ((hr19 r hnr.2.2.2.1).trans
        ((hr18 r hnr.2.2.1).trans (hr17 r hnr.2.1)))))))) hregs16
  have hctr_u24 : getU s24 al.centerAddr 10 = dmax.toNat := by
    have hctr_24 : getS s24 al.centerAddr 14 = dmax := by
      rw [getS_of_mem_eq hm24_16,
          getS_of_rdW_eq (fun j hj => hfr16 _
            (by simp only [AS18Layout.centerAddr, AS18Layout.as18Base, OFF_AS18_CENTER, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hj ⊢; omega)
            (by simp only [AS18Layout.centerAddr, AS18Layout.tmp2Addr, OFF_AS18_CENTER, OFF_AS18_TMP2] at hj ⊢; omega)),
          getS_of_mem_eq hm15_5,
          getS_of_rdW_eq (fun j hj => hmem5.rdW_eq
            (by simp only [AS18Layout.centerAddr, AS18Layout.as18Base, OFF_AS18_CENTER, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hj ⊢; omega)
            (by simp only [AS18Layout.centerAddr, AS18Layout.tmp2Addr, OFF_AS18_CENTER, OFF_AS18_TMP2] at hj ⊢; omega)),
          getS_of_mem_eq hm4_s, show (14 : Nat) = FP_L_W from rfl, hctr]
    have hlt_u : getU s24 al.centerAddr 14 < 2 ^ (64 * 14 - 1) := by
      by_contra hge
      unfold getS at hctr_24; rw [if_neg hge] at hctr_24
      have hlt_f : (getU s24 al.centerAddr 14 : Int) < ((2 ^ (64 * 14) : Nat) : Int) :=
        Int.ofNat_lt.mpr (getU_lt s24 al.centerAddr 14)
      linarith only [hctr_24, hdmax_pos, hlt_f]
    have hu14 : getU s24 al.centerAddr 14 = dmax.toNat := by
      unfold getS at hctr_24; rw [if_pos hlt_u] at hctr_24
      exact Int.ofNat.inj (hctr_24.trans (Int.toNat_of_nonneg hdmax_pos.le).symm)
    have hsp := getU_split s24 al.centerAddr 10 4
    rw [show 10 + 4 = 14 from rfl, hu14] at hsp
    have hlt640 : dmax.toNat < 2 ^ (64 * 10) := by
      have : (dmax.toNat : Int) < ((2 ^ (64 * 10) : Nat) : Int) := by
        rw [Int.toNat_of_nonneg hdmax_pos.le]; exact_mod_cast hdmax_lt
      exact Int.ofNat_lt.mp this
    have hhi0 : getU s24 (al.centerAddr + 8 * 10) 4 = 0 := by
      by_contra hne
      have h1 : 1 ≤ getU s24 (al.centerAddr + 8 * 10) 4 := Nat.pos_of_ne_zero hne
      have h2 : 2 ^ (64 * 10) ≤ 2 ^ (64 * 10) * getU s24 (al.centerAddr + 8 * 10) 4 :=
        Nat.le_mul_of_pos_right _ h1
      omega
    rw [hhi0, Nat.mul_zero, add_zero] at hsp
    exact hsp.symm
  have hdiv_r_eq : al.as18Base + 2368 = al.tmp2Addr + 8 * 10 := by
    simp only [AS18Layout.tmp2Addr, OFF_AS18_TMP2]
  obtain ⟨s25, r25, hpc25, hr25, _, hmem25, hquot25, _⟩ := run_bi_div_u (regions := regions) (s := s24)
    (pq := al.tmp1Addr) (pr := al.tmp2Addr + 8 * 10) (pa := al.tmp2Addr) (pb := al.centerAddr)
    (sb := al.bl.lay.sb) (M := 10) (L := 10) (ret := 2551)
    (hbuf_t1.sub (off := 0) (n := 10) (by decide))
    (by have h := hbuf_t2.sub (off := 10) (n := 11) (by decide); exact h)
    (hbuf_t2.sub (off := 0) (n := 10) (by decide)).toRead
    (hbuf_ctr.sub (off := 0) (n := 10) (by decide)).toRead
    al.bl.lay.hdr_ok
    (Or.inl (by simp only [AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_TMP1, OFF_AS18_TMP2]; omega))
    (Or.inl (by simp only [AS18Layout.tmp1Addr, AS18Layout.tmp2Addr, OFF_AS18_TMP1, OFF_AS18_TMP2]; omega))
    (Or.inr (by simp only [AS18Layout.centerAddr, AS18Layout.tmp1Addr, OFF_AS18_CENTER, OFF_AS18_TMP1]; omega))
    (Or.inr (by simp only [AS18Layout.tmp2Addr]; omega))
    (Or.inr (by simp only [AS18Layout.centerAddr, AS18Layout.tmp2Addr, OFF_AS18_CENTER, OFF_AS18_TMP2]; omega))
    (Or.inr (by simp only [AS18Layout.tmp1Addr, OFF_AS18_TMP1]; omega))
    (Or.inr (by simp only [AS18Layout.tmp2Addr, OFF_AS18_TMP2]; omega))
    (Or.inr (by simp only [AS18Layout.tmp2Addr, OFF_AS18_TMP2]; omega))
    (Or.inr (by simp only [AS18Layout.centerAddr, OFF_AS18_CENTER]; omega))
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hctr_u24]; omega) (by decide) hpc24 hx1_24
    (by rw [hr24 .x10 (by decide), hr23 .x10 (by decide), hr22 .x10 (by decide), hr21 .x10 (by decide),
            hr20 .x10 (by decide), hr19 .x10 (by decide), hr18 .x10 (by decide), hx10_17]; rfl)
    (by rw [hr24 .x11 (by decide), hr23 .x11 (by decide), hr22 .x11 (by decide), hr21 .x11 (by decide),
            hr20 .x11 (by decide), hr19 .x11 (by decide), hx11_18, hdiv_r_eq])
    (by rw [hr24 .x12 (by decide), hr23 .x12 (by decide), hr22 .x12 (by decide), hr21 .x12 (by decide),
            hr20 .x12 (by decide), hx12_19]; rfl)
    (by rw [hr24 .x13 (by decide), hr23 .x13 (by decide), hr22 .x13 (by decide), hr21 .x13 (by decide), hx13_20]; rfl)
    (by rw [hr24 .x14 (by decide), hr23 .x14 (by decide), hr22 .x14 (by decide)]; simpa using hx14_21)
    (by rw [hr24 .x15 (by decide), hr23 .x15 (by decide)]; simpa using hx15_22)
    hregs24.hx21
  have hregs25 : FPRegs al.bl.lay s25 := FPRegs.of_sregs (fun r hr => hr25 r
    (by unfold IsCalleeSaved; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
    (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs24
  have hquot25_eq : getU s25 al.tmp1Addr 10 = oracleInitPi dmax := by
    rw [hquot25, getU_of_mem_eq hm24_16, ht2_num, hctr_u24]; rfl
  -- 2551..2560: bi_copy(PI_OVER_S2, TMP1, 4); sd LADDER = 0 -> 2561
  obtain ⟨s26, r26, hpc26, hm26, hx28_26, hr26⟩ := call_as18_get_base al hk1 (idx := 2551) (by omega) hpc25 dec_2551
    (pc_jal_bwd (idx := 2551) (off := 2094648) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs25
  have hregs26 := fpRegs_of_as18_get_base hr26 hregs25
  obtain ⟨s27, r27, hpc27, hm27, hx10_27, hr27⟩ := step_addi_nat_ex (regions := regions) (s := s26)
    (idx := 2552) (rd := .x10) (rs1 := .x0) (a := 0) (off := 1920) (by omega) hpc26 dec_2552 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s28, r28, hpc28, hm28, hx10_28, hr28⟩ := step_add_bv_ex (regions := regions) (s := s27)
    (idx := 2553) (rd := .x10) (rs1 := .x28) (rs2 := .x10) (by omega) hpc27 dec_2553 (by decide)
  have hx10_28_val : s28.getReg .x10 = BitVec.ofNat 64 al.piOverS2Addr := by
    have h27 : s27.getReg .x10 = BitVec.ofNat 64 1920 := by simpa using hx10_27
    rw [hx10_28, hr27 .x28 (by decide), hx28_26, h27, ← BitVec.ofNat_add]; rfl
  obtain ⟨s29, r29, hpc29, hm29, hx11_29, hr29⟩ := step_lui1_addi_add_ex (regions := regions) (s := s28)
    (idx := 2554) (base := al.as18Base) (imm := OFF_AS18_TMP1) (rd := .x11)
    (by omega) (by decide) (by decide) (by decide) (by decide) hpc28
    ((hr28 .x28 (by decide)).trans ((hr27 .x28 (by decide)).trans hx28_26)) dec_2554 dec_2555 dec_2556
  obtain ⟨s30, r30, hpc30, hm30, hx12_30, hr30⟩ := step_addi_nat_ex (regions := regions) (s := s29)
    (idx := 2557) (rd := .x12) (rs1 := .x0) (a := 0) (off := 4) (by omega) hpc29 dec_2557 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s31, r31, hpc31, hm31, hx1_31, hr31⟩ := step_jal_ex (regions := regions) (s := s30)
    (idx := 2558) (rd := .x1) (off := (2087316 : BitVec 21)) (target := lbl_bi_copy) (by omega) hpc30 dec_2558
    (pc_jal_bwd (idx := 2558) (off := 2087316) (target := lbl_bi_copy) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm31_25 : s31.mem = s25.mem := hm31.trans (hm30.trans (hm29.trans (hm28.trans (hm27.trans hm26))))
  have hregs31 : FPRegs al.bl.lay s31 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr31 r hnr.1).trans ((hr30 r hnr.2.2.2).trans ((hr29 r hnr.2.2.1).trans
      ((hr28 r hnr.2.1).trans (hr27 r hnr.2.1))))) hregs26
  obtain ⟨s32, r32, hpc32, hr32, hmem32, hcp32⟩ := run_bi_copy_words (regions := regions) (s := s31)
    (dst := al.piOverS2Addr) (src := al.tmp1Addr) (L := 4) (ret := 2559)
    hbuf_pi (hbuf_t1.sub (off := 0) (n := 4) (by decide)).toRead
    (Or.inr (Or.inl (by simp only [AS18Layout.piOverS2Addr, AS18Layout.tmp1Addr, OFF_AS18_PI_OVER_S2, OFF_AS18_TMP1]; omega)))
    (by decide) (by decide) hpc31 hx1_31
    (by rw [hr31 .x10 (by decide), hr30 .x10 (by decide), hr29 .x10 (by decide), hx10_28_val])
    (by rw [hr31 .x11 (by decide), hr30 .x11 (by decide), hx11_29]; rfl)
    (by rw [hr31 .x12 (by decide)]; simpa using hx12_30)
  have hregs32 : FPRegs al.bl.lay s32 := FPRegs.of_sregs (fun r hr => hr32 r (by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs31
  obtain ⟨s33, r33, hpc33, hm33, hx28_33, hr33⟩ := call_as18_get_base al hk1 (idx := 2559) (by omega) hpc32 dec_2559
    (pc_jal_bwd (idx := 2559) (off := 2094616) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs32
  have hregs33 := fpRegs_of_as18_get_base hr33 hregs32
  obtain ⟨s34, r34, hpc34, hwr34, hfr34, hr34⟩ := step_sd_ex (regions := regions) (s := s33)
    (idx := 2560) (addr := al.as18Base + 24) (by omega) hpc33 dec_2560
    (by rw [hx28_33, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    hw_lad.1 hw_lad.2.1 hw_lad.2.2
  have hpi34 : getU s34 al.piOverS2Addr 4 = oracleInitPi dmax % 2 ^ 256 := by
    have hsp := getU_split s25 al.tmp1Addr 4 6
    rw [show 4 + 6 = 10 from rfl, hquot25_eq] at hsp
    have hlo : getU s25 al.tmp1Addr 4 = oracleInitPi dmax % 2 ^ 256 := by
      have hlt4 := getU_lt s25 al.tmp1Addr 4
      rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt4]
    have hcp : getU s32 al.piOverS2Addr 4 = getU s31 al.tmp1Addr 4 := by
      unfold getU; exact Finset.sum_congr rfl fun j hj => by rw [hcp32 j (Finset.mem_range.mp hj)]
    rw [getU_of_rdW_eq (fun j hj => hfr34 _
          (by simp only [AS18Layout.piOverS2Addr, AS18Layout.as18Base, OFF_AS18_PI_OVER_S2, AS18_EXTRA_WORDS, AS18_HDR_WORDS] at hlt_as18 hj ⊢; omega)
          (by simp only [AS18Layout.piOverS2Addr, OFF_AS18_PI_OVER_S2] at hj ⊢; omega)),
        getU_of_mem_eq hm33, hcp, getU_of_mem_eq hm31_25, hlo]
  have hmem_all : MemExcept s s34 (OrInitPiMod al) := by
    have hm1 : MemExcept s s5 (OrInitPiMod al) :=
      (MemExcept.of_mem_eq hm4_s _).trans ((MemExcept.of_memOnlyIn_range hmem5).mono fun a ha =>
        Or.inr (Or.inl (by simp only [InRange, AS18Layout.tmp2Addr, FP_L_W] at ha ⊢; omega)))
    have hm2 : MemExcept s5 s16 (OrInitPiMod al) :=
      (MemExcept.of_mem_eq hm15_5 _).trans fun a ha hnot =>
        hfr16 a ha (fun heq => hnot (Or.inr (Or.inl (by subst heq; simp only [InRange, AS18Layout.tmp2Addr, FP_L_W]; omega))))
    have hm3 : MemExcept s16 s25 (OrInitPiMod al) :=
      (MemExcept.of_mem_eq hm24_16 _).trans (hmem25.mono fun a ha => by
        rcases ha with h | h | h
        · exact Or.inl (by simp only [InRange, AS18Layout.tmp1Addr, FP_L_W] at h ⊢; omega)
        · exact Or.inr (Or.inl (by simp only [InRange, AS18Layout.tmp2Addr, FP_L_W] at h ⊢; omega))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by rcases h with rfl | h <;> simp only [InRange] at * <;> exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩)))))
    have hm4 : MemExcept s25 s34 (OrInitPiMod al) :=
      (MemExcept.of_mem_eq hm31_25 _).trans (((MemExcept.of_memOnlyIn_range hmem32).mono fun a ha => Or.inr (Or.inr (Or.inl ha))).trans
        ((MemExcept.of_mem_eq hm33 _).trans fun a ha hnot =>
          hfr34 a ha (fun heq => hnot (Or.inr (Or.inr (Or.inr (Or.inl (by subst heq; rfl))))))))
    exact hm1.trans (hm2.trans (hm3.trans hm4))
  have hr_a := ((((r1.thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo r5)
  have hr_b := ((((((((((r6.thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
    (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
    (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo r15).thenDo
    (GuardedRunsLe.of_exact r16))
  have hr_c := ((((((((r17.thenDo r18).thenDo r19).thenDo r20).thenDo (GuardedRunsLe.of_exact r21)).thenDo
    (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).thenDo r25)
  have hr_d := ((((((((r26.thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo r29).thenDo
    (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo r32).thenDo r33).thenDo
    (GuardedRunsLe.of_exact r34))
  exact ⟨s34, (((hr_a.thenDo hr_b).thenDo hr_c).thenDo hr_d).mono (by decide) (by decide),
    hpc34, FPRegs.of_sregs (fun r _ => hr34 r) hregs33, hmem_all, hpi34,
    by rw [show al.as18Base + OFF_AS18_LADDER = al.as18Base + 24 from rfl, hwr34, getReg_x0]⟩

-- =====================================================================
-- 6. `or_coset_lp` (`2589..2598`): Mod-2 Coset Index Computation
-- =====================================================================

theorem or_coset_lp_spec {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {m : Nat} {cur : Fin m → Int} (hm : m ≤ AS18_BETA) :
    ∀ (rem u : Nat) (s : State) (acc : Nat),
      u + rem = m → acc < 2 ^ u →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_coset_lp) →
      FPRegs al.bl.lay s →
      s.getReg .x28 = BitVec.ofNat 64 al.as18Base →
      s.getReg .x29 = BitVec.ofNat 64 m →
      s.getReg .x7 = BitVec.ofNat 64 u →
      s.getReg .x6 = BitVec.ofNat 64 acc →
      (∀ w : Fin m, rdW s (al.curVecAddr w.val) = BitVec.ofInt 64 (cur w)) →
      ∃ sf : State, GuardedRunsLe regions s sf (1 + rem * 9) (1 + rem * 9) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_coset_done) ∧
        sf.mem = s.mem ∧
        FPRegs al.bl.lay sf ∧
        sf.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
        sf.getReg .x6 = BitVec.ofNat 64 (acc + ∑ w : Fin m, if u ≤ w.val then (if cur w % 2 = 0 then 0 else 2 ^ w.val) else 0) := by
  have hm44 : m ≤ 44 := hm
  intro rem
  induction rem with
  | zero =>
    intro u s acc hum _ hpc hregs hx28 hx29 hx7 hx6 _
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 2589) (target := 2598) (by omega) hpc dec_2589 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7, hx29, bv64_slt_false_of_ge (by omega) (by omega), hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
          exact congrArg s.setPC (pc_branch_fwd (idx := 2589) (off := 36) (target := 2598) (by decide) (by decide)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by decide) (by decide), hpc1, hm1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs, (hr1 .x28).trans hx28, ?_⟩
    rw [hr1 .x6, hx6]
    have hz : (∑ w : Fin m, if u ≤ w.val then (if cur w % 2 = 0 then 0 else 2 ^ w.val) else 0) = 0 :=
      Finset.sum_eq_zero fun w _ => by rw [if_neg (by have := w.isLt; omega)]
    rw [hz, add_zero]
  | succ rem ih =>
    intro u s acc hum hacc hpc hregs hx28 hx29 hx7 hx6 hcur
    let hu_fin : Fin m := ⟨u, by omega⟩
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 2589) (target := 2590) (by omega) hpc dec_2589 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7, hx29, bv64_slt_true_of_lt (by omega) (by omega), hpc]
          simp only [not_true_eq_false, ↓reduceIte]; rfl)
    obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_slli_bv_or (regions := regions) (s := s1)
      (idx := 2590) (rd := .x30) (rs1 := .x7) (sh := 3) (by omega) hpc1 dec_2590 (by decide)
    have hx30_2_val : s2.getReg .x30 = BitVec.ofNat 64 (8 * u) := by
      rw [hx30_2, hr1 .x7, hx7]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [show (3 : BitVec 6).toNat = 3 by decide]; omega
    obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_add_bv_ex (regions := regions) (s := s2)
      (idx := 2591) (rd := .x30) (rs1 := .x28) (rs2 := .x30) (by omega) hpc2 dec_2591 (by decide)
    have hx30_3_val : s3.getReg .x30 = BitVec.ofNat 64 (al.as18Base + 8 * u) := by
      rw [hx30_3, hr2 .x28 (by decide), hr1 .x28, hx28, hx30_2_val, ← BitVec.ofNat_add]
    have hw_cv := (al.curVec_word_ok (u := u) (by omega)).toRead
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 2592) (rd := .x31) (addr := al.curVecAddr u) (by omega) hpc3 dec_2592
      (by rw [hx30_3_val, show (256 : BitVec 12) = BitVec.ofNat 12 256 from rfl, bv64_add_sext12_nat (by decide)]
          exact congrArg (BitVec.ofNat 64) (by simp only [AS18Layout.curVecAddr, OFF_AS18_CUR_VEC]; omega))
      hw_cv.1 hw_cv.2.1 hw_cv.2.2 (by decide)
    have hx31_4_val : s4.getReg .x31 = BitVec.ofInt 64 (cur hu_fin) := by
      rw [hx31_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]; exact hcur hu_fin
    obtain ⟨s5, r5, hpc5, hm5, hx31_5, hr5⟩ := step_andi_bv_or (regions := regions) (s := s4)
      (idx := 2593) (rd := .x31) (rs1 := .x31) (imm := 1) (by omega) hpc4 dec_2593 (by decide)
    have hx31_5_val : s5.getReg .x31 = BitVec.ofNat 64 (if cur hu_fin % 2 = 0 then 0 else 1) := by
      rw [hx31_5, hx31_4_val]; exact bv64_andi1_ofInt (cur hu_fin)
    obtain ⟨s6, r6, hpc6, hm6, hx31_6, hr6⟩ := step_sll_bv_or (regions := regions) (s := s5)
      (idx := 2594) (rd := .x31) (rs1 := .x31) (rs2 := .x7) (by omega) hpc5 dec_2594 (by decide)
    have hx7_5 : s5.getReg .x7 = BitVec.ofNat 64 u :=
      (hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7))))
    have hx31_6_val : s6.getReg .x31 = BitVec.ofNat 64 (if cur hu_fin % 2 = 0 then 0 else 2 ^ u) := by
      rw [hx31_6, hx31_5_val, hx7_5]
      have hu64 : (BitVec.ofNat 64 u).toNat % 64 = u := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hu64]
      split_ifs
      · simp
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp only [Nat.one_mod, Nat.shiftLeft_eq, one_mul]
    obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_or_bv_or (regions := regions) (s := s6)
      (idx := 2595) (rd := .x6) (rs1 := .x6) (rs2 := .x31) (by omega) hpc6 dec_2595 (by decide)
    have hx6_6 : s6.getReg .x6 = BitVec.ofNat 64 acc :=
      (hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans
        ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)))))
    let bit_u := if cur hu_fin % 2 = 0 then 0 else 2 ^ u
    have hx6_7_val : s7.getReg .x6 = BitVec.ofNat 64 (acc + bit_u) := by
      rw [hx6_7, hx6_6, hx31_6_val]
      dsimp only [bit_u]
      split_ifs with h0
      · simp
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have hu_lt64 : 2 ^ u < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
        have hacc_lt : acc < 2 ^ 64 := lt_trans hacc hu_lt64
        have hsum_lt : acc + 2 ^ u < 2 ^ 64 := by
          have : 2 ^ (u + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
          rw [pow_succ] at this; omega
        rw [Nat.mod_eq_of_lt hacc_lt, Nat.mod_eq_of_lt hu_lt64, Nat.mod_eq_of_lt hsum_lt]
        simpa using nat_lor_mul_two_pow (a := acc) (b := 1) (k := u) hacc
    obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_addi_nat_ex (regions := regions) (s := s7)
      (idx := 2596) (rd := .x7) (rs1 := .x7) (a := u) (off := 1) (by omega) hpc7 dec_2596
      ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_5)) (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8)
      (idx := 2597) (target := 2589) (off := (2097120 : BitVec 21)) (by omega) hpc8 dec_2597
      (pc_jal_bwd (idx := 2597) (off := 2097120) (target := 2589) (by decide) (by decide) (by decide) (by decide))
    have hm9_s : s9.mem = s.mem :=
      hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
    have hregs9 : FPRegs al.bl.lay s9 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr9 r).trans ((hr8 r hnr.2.1).trans ((hr7 r hnr.1).trans ((hr6 r hnr.2.2.2).trans
        ((hr5 r hnr.2.2.2).trans ((hr4 r hnr.2.2.2).trans ((hr3 r hnr.2.2.1).trans
          ((hr2 r hnr.2.2.1).trans (hr1 r))))))))) hregs
    have hacc' : acc + bit_u < 2 ^ (u + 1) := by
      dsimp only [bit_u]; rw [pow_succ]; split_ifs <;> omega
    obtain ⟨sf, rf, hpcf, hmf, hregsf, hx28f, hx6f⟩ := ih (u + 1) s9 (acc + bit_u) (by omega) hacc' hpc9 hregs9
      ((hr9 .x28).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans
        ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans
          ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)))))))))
      ((hr9 .x29).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans
        ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans
          ((hr2 .x29 (by decide)).trans ((hr1 .x29).trans hx29)))))))))
      ((hr9 .x7).trans hx7_8)
      ((hr9 .x6).trans ((hr8 .x6 (by decide)).trans hx6_7_val))
      (fun w => by rw [rdW_of_mem_eq hm9_s]; exact hcur w)
    have hr_step := ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo ((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)))
    refine ⟨sf, (hr_step.thenDo rf).mono (by omega) (by omega), hpcf, hmf.trans hm9_s, hregsf, hx28f, ?_⟩
    rw [hx6f]; congr 1
    have hsplit : (∑ w : Fin m, if u ≤ w.val then (if cur w % 2 = 0 then 0 else 2 ^ w.val) else 0) =
        bit_u + ∑ w : Fin m, if u + 1 ≤ w.val then (if cur w % 2 = 0 then 0 else 2 ^ w.val) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hu_fin)]
      congr 1
      · simp [hu_fin, bit_u]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hu_fin)]
        have hzero : (if u + 1 ≤ hu_fin.val then (if cur hu_fin % 2 = 0 then 0 else 2 ^ hu_fin.val) else 0) = 0 := by
          simp [hu_fin]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hne : w.val ≠ u := fun h => (Finset.mem_erase.mp hw).1 (Fin.ext h)
        have : (u ≤ w.val) ↔ (u + 1 ≤ w.val) := by omega
        simp [this]
    omega

-- =====================================================================
-- 7. `or_avg_lp` (`2620..2635`): Collision Diff & Average Loop
-- =====================================================================

/-- Memory modified by `or_avg_lp` starting at index `u`: `DIFF_VEC[u..]` and `AVG_VEC[u..]`. -/
def OrAvgModFrom {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (u : Nat) (a : Nat) : Prop :=
  InRange a (al.diffVecAddr u) (al.diffVecAddr AS18_BETA) ∨
  InRange a (al.avgVecAddr u) (al.avgVecAddr AS18_BETA)

/-- Memory modified by `or_avg_lp` (`2620..2635`): `DIFF_VEC` and `AVG_VEC`. -/
def OrAvgMod {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (a : Nat) : Prop :=
  InRange a (al.diffVecAddr 0) (al.diffVecAddr AS18_BETA) ∨
  InRange a (al.avgVecAddr 0) (al.avgVecAddr AS18_BETA)

private theorem bv64_or_eq_zero_iff (a b : BitVec 64) :
    (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha : a = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun v => v.getLsbD i) h
      rw [show (0 : BitVec 64) = 0#64 from rfl] at hi ⊢
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi ⊢
      exact hi.1
    have hb : b = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun v => v.getLsbD i) h
      rw [show (0 : BitVec 64) = 0#64 from rfl] at hi ⊢
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi ⊢
      exact hi.2
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bv64_ofInt_eq_zero_iff {x : Int}
    (hlo : -((2 : Int) ^ 62) ≤ x) (hhi : x < (2 : Int) ^ 62) :
    BitVec.ofInt 64 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have ht : (BitVec.ofInt 64 x).toInt = 0 := by rw [h]; rfl
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at ht
    exact ht
  · rintro rfl; rfl

theorem or_avg_lp_spec {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) {m t idx : Nat}
    {slot cur : Fin m → Int}
    (hm : m ≤ AS18_BETA) (ht : t < AS18_T) (hidx : idx < 2 ^ AS18_BETA)
    (hslot_b : ∀ w : Fin m, |slot w| ≤ (2 : Int) ^ 60)
    (hcur_b : ∀ w : Fin m, |cur w| ≤ (2 : Int) ^ 60) :
    ∀ (rem u : Nat) (s : State) (nz : BitVec 64),
      u + rem = m →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_avg_lp) →
      FPRegs al.bl.lay s →
      s.getReg .x28 = BitVec.ofNat 64 al.as18Base →
      s.getReg .x29 = BitVec.ofNat 64 m →
      s.getReg .x5 = BitVec.ofNat 64 (al.slotGenAddr t idx) →
      s.getReg .x7 = BitVec.ofNat 64 u →
      s.getReg .x6 = nz →
      (∀ w : Fin m, rdW s (al.slotCoordAddr t idx w.val) = BitVec.ofInt 64 (slot w)) →
      (∀ w : Fin m, rdW s (al.curVecAddr w.val) = BitVec.ofInt 64 (cur w)) →
      ∃ sf : State, GuardedRunsLe regions s sf (1 + rem * 15) (1 + rem * 15) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_avg_done) ∧
        FPRegs al.bl.lay sf ∧
        MemExcept s sf (OrAvgModFrom al u) ∧
        sf.getReg .x28 = BitVec.ofNat 64 al.as18Base ∧
        (sf.getReg .x6 = 0 ↔ nz = 0 ∧ ∀ w : Fin m, u ≤ w.val → (slot w - cur w) / 2 = 0) ∧
        (∀ w : Fin m, u ≤ w.val → rdW sf (al.diffVecAddr w.val) = BitVec.ofInt 64 ((slot w - cur w) / 2)) ∧
        (∀ w : Fin m, u ≤ w.val → rdW sf (al.avgVecAddr w.val) = BitVec.ofInt 64 ((slot w + cur w) / 2)) := by
  have hm44 : m ≤ 44 := hm
  intro rem
  induction rem with
  | zero =>
    intro u s nz hum hpc hregs hx28 hx29 hx5 hx7 hx6 _ _
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 2620) (target := 2635) (by omega) hpc dec_2620 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7, hx29, bv64_slt_false_of_ge (by omega) (by omega), hpc]
          simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
          exact congrArg s.setPC (pc_branch_fwd (idx := 2620) (off := 60) (target := 2635) (by decide) (by decide)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by decide) (by decide), hpc1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs, MemExcept.of_mem_eq hm1 _, (hr1 .x28).trans hx28,
      ?_, fun w hw => by omega, fun w hw => by omega⟩
    rw [hr1 .x6, hx6]
    exact ⟨fun h => ⟨h, fun w hw => by omega⟩, fun h => h.1⟩
  | succ rem ih =>
    intro u s nz hum hpc hregs hx28 hx29 hx5 hx7 hx6 hslot hcur
    let hu_fin : Fin m := ⟨u, by omega⟩
    have hsb := hslot_b hu_fin
    have hcb := hcur_b hu_fin
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 2620) (target := 2621) (by omega) hpc dec_2620 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx7, hx29, bv64_slt_true_of_lt (by omega) (by omega), hpc]
          simp only [not_true_eq_false, ↓reduceIte]; rfl)
    obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_slli_bv_or (regions := regions) (s := s1)
      (idx := 2621) (rd := .x30) (rs1 := .x7) (sh := 3) (by omega) hpc1 dec_2621 (by decide)
    have hx30_2_val : s2.getReg .x30 = BitVec.ofNat 64 (8 * u) := by
      rw [hx30_2, hr1 .x7, hx7]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [show (3 : BitVec 6).toNat = 3 by decide]; omega
    obtain ⟨s3, r3, hpc3, hm3, hx31_3, hr3⟩ := step_add_bv_ex (regions := regions) (s := s2)
      (idx := 2622) (rd := .x31) (rs1 := .x5) (rs2 := .x30) (by omega) hpc2 dec_2622 (by decide)
    have hx31_3_val : s3.getReg .x31 = BitVec.ofNat 64 (al.slotGenAddr t idx + 8 * u) := by
      rw [hx31_3, hr2 .x5 (by decide), hr1 .x5, hx5, hx30_2_val, ← BitVec.ofNat_add]
    have hw_sv := (al.slotCoord_word_ok ht hidx (u := u) (by omega)).toRead
    obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 2623) (rd := .x10) (addr := al.slotCoordAddr t idx u) (by omega) hpc3 dec_2623
      (by rw [hx31_3_val, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]
          exact congrArg (BitVec.ofNat 64) (by simp only [AS18Layout.slotCoordAddr, AS18Layout.slotGenAddr]; omega))
      hw_sv.1 hw_sv.2.1 hw_sv.2.2 (by decide)
    have hx10_4_val : s4.getReg .x10 = BitVec.ofInt 64 (slot hu_fin) := by
      rw [hx10_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]; exact hslot hu_fin
    obtain ⟨s5, r5, hpc5, hm5, hx31_5, hr5⟩ := step_add_bv_ex (regions := regions) (s := s4)
      (idx := 2624) (rd := .x31) (rs1 := .x28) (rs2 := .x30) (by omega) hpc4 dec_2624 (by decide)
    have hx31_5_val : s5.getReg .x31 = BitVec.ofNat 64 (al.as18Base + 8 * u) := by
      rw [hx31_5, hr4 .x28 (by decide), hr3 .x28 (by decide), hr2 .x28 (by decide), hr1 .x28, hx28,
          hr4 .x30 (by decide), hr3 .x30 (by decide), hx30_2_val, ← BitVec.ofNat_add]
    have hw_cv := (al.curVec_word_ok (u := u) (by omega)).toRead
    obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
      (idx := 2625) (rd := .x11) (addr := al.curVecAddr u) (by omega) hpc5 dec_2625
      (by rw [hx31_5_val, show (256 : BitVec 12) = BitVec.ofNat 12 256 from rfl, bv64_add_sext12_nat (by decide)]
          exact congrArg (BitVec.ofNat 64) (by simp only [AS18Layout.curVecAddr, OFF_AS18_CUR_VEC]; omega))
      hw_cv.1 hw_cv.2.1 hw_cv.2.2 (by decide)
    have hx11_6_val : s6.getReg .x11 = BitVec.ofInt 64 (cur hu_fin) := by
      rw [hx11_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))]; exact hcur hu_fin
    obtain ⟨s7, r7, hpc7, hm7, hx12_7, hr7⟩ := step_sub_bv_or (regions := regions) (s := s6)
      (idx := 2626) (rd := .x12) (rs1 := .x10) (rs2 := .x11) (by omega) hpc6 dec_2626 (by decide)
    have hx10_6 : s6.getReg .x10 = BitVec.ofInt 64 (slot hu_fin) :=
      (hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans hx10_4_val)
    have hx12_7_val : s7.getReg .x12 = BitVec.ofInt 64 (slot hu_fin - cur hu_fin) := by
      rw [hx12_7, hx10_6, hx11_6_val]
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
      have h1 : Int.bmod (slot hu_fin) (2 ^ 64) = slot hu_fin :=
        Int.bmod_eq_of_le (by have := abs_le.mp hsb; omega) (by have := abs_le.mp hsb; omega)
      have h2 : Int.bmod (cur hu_fin) (2 ^ 64) = cur hu_fin :=
        Int.bmod_eq_of_le (by have := abs_le.mp hcb; omega) (by have := abs_le.mp hcb; omega)
      rw [h1, h2]
    obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_srai_bv_or (regions := regions) (s := s7)
      (idx := 2627) (rd := .x12) (rs1 := .x12) (sh := 1) (by omega) hpc7 dec_2627 (by decide)
    have hx12_8_val : s8.getReg .x12 = BitVec.ofInt 64 ((slot hu_fin - cur hu_fin) / 2) := by
      rw [hx12_8, hx12_7_val, show (1 : BitVec 6).toNat = 1 by decide]
      exact bv64_shr1_ofInt (by have := abs_le.mp hsb; have := abs_le.mp hcb; omega)
        (by have := abs_le.mp hsb; have := abs_le.mp hcb; omega)
    obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_or_bv_or (regions := regions) (s := s8)
      (idx := 2628) (rd := .x6) (rs1 := .x6) (rs2 := .x12) (by omega) hpc8 dec_2628 (by decide)
    have hx6_8 : s8.getReg .x6 = nz :=
      (hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans
        ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans
          ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)))))))
    have hx6_9_val : s9.getReg .x6 = nz ||| BitVec.ofInt 64 ((slot hu_fin - cur hu_fin) / 2) := by
      rw [hx6_9, hx6_8, hx12_8_val]
    have hw_dv := al.diffVec_word_ok (u := u) (by omega)
    have hx31_9 : s9.getReg .x31 = BitVec.ofNat 64 (al.as18Base + 8 * u) :=
      (hr9 .x31 (by decide)).trans ((hr8 .x31 (by decide)).trans ((hr7 .x31 (by decide)).trans
        ((hr6 .x31 (by decide)).trans hx31_5_val)))
    obtain ⟨s10, r10, hpc10, hwr10, hfr10, hr10⟩ := step_sd_ex (regions := regions) (s := s9)
      (idx := 2629) (addr := al.diffVecAddr u) (by omega) hpc9 dec_2629
      (by rw [hx31_9, show (640 : BitVec 12) = BitVec.ofNat 12 640 from rfl, bv64_add_sext12_nat (by decide)]
          exact congrArg (BitVec.ofNat 64) (by simp only [AS18Layout.diffVecAddr, OFF_AS18_DIFF_VEC]; omega))
      hw_dv.1 hw_dv.2.1 hw_dv.2.2
    have hdiff_10 : rdW s10 (al.diffVecAddr u) = BitVec.ofInt 64 ((slot hu_fin - cur hu_fin) / 2) := by
      rw [hwr10, hr9 .x12 (by decide), hx12_8_val]
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_add_bv_ex (regions := regions) (s := s10)
      (idx := 2630) (rd := .x12) (rs1 := .x10) (rs2 := .x11) (by omega) hpc10 dec_2630 (by decide)
    have hx12_11_val : s11.getReg .x12 = BitVec.ofInt 64 (slot hu_fin + cur hu_fin) := by
      rw [hx12_11, hr10 .x10, hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide), hx10_6,
          hr10 .x11, hr9 .x11 (by decide), hr8 .x11 (by decide), hr7 .x11 (by decide), hx11_6_val, ← BitVec.ofInt_add]
    obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_srai_bv_or (regions := regions) (s := s11)
      (idx := 2631) (rd := .x12) (rs1 := .x12) (sh := 1) (by omega) hpc11 dec_2631 (by decide)
    have hx12_12_val : s12.getReg .x12 = BitVec.ofInt 64 ((slot hu_fin + cur hu_fin) / 2) := by
      rw [hx12_12, hx12_11_val, show (1 : BitVec 6).toNat = 1 by decide]
      exact bv64_shr1_ofInt (by have := abs_le.mp hsb; have := abs_le.mp hcb; omega)
        (by have := abs_le.mp hsb; have := abs_le.mp hcb; omega)
    have hw_av := al.avgVec_word_ok (u := u) (by omega)
    obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12)
      (idx := 2632) (addr := al.avgVecAddr u) (by omega) hpc12 dec_2632
      (by rw [hr12 .x31 (by decide), hr11 .x31 (by decide), hr10 .x31, hx31_9,
              show (1024 : BitVec 12) = BitVec.ofNat 12 1024 from rfl, bv64_add_sext12_nat (by decide)]
          exact congrArg (BitVec.ofNat 64) (by simp only [AS18Layout.avgVecAddr, OFF_AS18_AVG_VEC]; omega))
      hw_av.1 hw_av.2.1 hw_av.2.2
    have havg_13 : rdW s13 (al.avgVecAddr u) = BitVec.ofInt 64 ((slot hu_fin + cur hu_fin) / 2) := by
      rw [hwr13, hx12_12_val]
    have hx7_13 : s13.getReg .x7 = BitVec.ofNat 64 u :=
      (hr13 .x7).trans ((hr12 .x7 (by decide)).trans ((hr11 .x7 (by decide)).trans ((hr10 .x7).trans
        ((hr9 .x7 (by decide)).trans ((hr8 .x7 (by decide)).trans ((hr7 .x7 (by decide)).trans
          ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans
            ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7))))))))))))
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_addi_nat_ex (regions := regions) (s := s13)
      (idx := 2633) (rd := .x7) (rs1 := .x7) (a := u) (off := 1) (by omega) hpc13 dec_2633 hx7_13
      (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hr15⟩ := step_j_ex (regions := regions) (s := s14)
      (idx := 2634) (target := 2620) (off := (2097096 : BitVec 21)) (by omega) hpc14 dec_2634
      (pc_jal_bwd (idx := 2634) (off := 2097096) (target := 2620) (by decide) (by decide) (by decide) (by decide))
    have hm9_s : s9.mem = s.mem :=
      hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
    have hm12_10 : s12.mem = s10.mem := hm12.trans hm11
    have hm15_13 : s15.mem = s13.mem := hm15.trans hm14
    have hmem_step : MemExcept s s15 (OrAvgModFrom al u) := by
      have hm_a : MemExcept s s10 (OrAvgModFrom al u) :=
        (MemExcept.of_mem_eq hm9_s _).trans fun a ha hnot =>
          hfr10 a ha (fun heq => hnot (Or.inl (by subst heq; simp only [InRange, AS18Layout.diffVecAddr]; omega)))
      have hm_b : MemExcept s10 s15 (OrAvgModFrom al u) :=
        MemExcept.trans (MemExcept.of_mem_eq hm12_10 _)
          (MemExcept.trans (fun a ha hnot =>
            hfr13 a ha (fun heq => hnot (Or.inr (by subst heq; simp only [InRange, AS18Layout.avgVecAddr]; omega))))
            (MemExcept.of_mem_eq hm15_13 _))
      exact hm_a.trans hm_b
    have hdiff_15 : rdW s15 (al.diffVecAddr u) = BitVec.ofInt 64 ((slot hu_fin - cur hu_fin) / 2) := by
      rw [rdW_of_mem_eq hm15_13,
          hfr13 _ (by have := hw_dv.1; unfold MEMORY_BYTES at this; omega)
            (by simp only [AS18Layout.diffVecAddr, AS18Layout.avgVecAddr,
              OFF_AS18_DIFF_VEC, OFF_AS18_AVG_VEC] at *; omega),
          rdW_of_mem_eq hm12_10, hdiff_10]
    have havg_15 : rdW s15 (al.avgVecAddr u) = BitVec.ofInt 64 ((slot hu_fin + cur hu_fin) / 2) := by
      rw [rdW_of_mem_eq hm15_13, havg_13]
    have hregs15 : FPRegs al.bl.lay s15 := FPRegs.of_sregs (fun r hr =>
      have hnr : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      (hr15 r).trans ((hr14 r hnr.2.1).trans ((hr13 r).trans ((hr12 r hnr.2.2.2.2.1).trans
        ((hr11 r hnr.2.2.2.2.1).trans ((hr10 r).trans ((hr9 r hnr.1).trans ((hr8 r hnr.2.2.2.2.1).trans
          ((hr7 r hnr.2.2.2.2.1).trans ((hr6 r hnr.2.2.2.1).trans ((hr5 r hnr.2.2.2.2.2.2).trans
            ((hr4 r hnr.2.2.1).trans ((hr3 r hnr.2.2.2.2.2.2).trans ((hr2 r hnr.2.2.2.2.2.1).trans
              (hr1 r))))))))))))))) hregs
    have hslot15 : ∀ w : Fin m, rdW s15 (al.slotCoordAddr t idx w.val) = BitVec.ofInt 64 (slot w) := fun w => by
      rw [hmem_step _ (by have := (al.slotCoord_word_ok ht hidx (u := w.val) (by omega)).1; unfold MEMORY_BYTES at this; omega)
            (by rintro (h | h) <;> simp only [InRange, AS18Layout.slotCoordAddr, AS18Layout.slotAddr,
                  AS18Layout.as18TableBase, AS18Layout.diffVecAddr, AS18Layout.avgVecAddr,
                  OFF_AS18_DIFF_VEC, OFF_AS18_AVG_VEC, AS18_HDR_WORDS, AS18_BETA] at h <;> omega)]
      exact hslot w
    have hcur15 : ∀ w : Fin m, rdW s15 (al.curVecAddr w.val) = BitVec.ofInt 64 (cur w) := fun w => by
      rw [hmem_step _ (by have := (al.curVec_word_ok (u := w.val) (by omega)).1; unfold MEMORY_BYTES at this; omega)
            (by rintro (h | h) <;> simp only [InRange, AS18Layout.curVecAddr, AS18Layout.diffVecAddr,
                  AS18Layout.avgVecAddr, OFF_AS18_CUR_VEC, OFF_AS18_DIFF_VEC, OFF_AS18_AVG_VEC, AS18_BETA] at h <;> omega)]
      exact hcur w
    have hx28_15 : s15.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
      (hr15 .x28).trans ((hr14 .x28 (by decide)).trans ((hr13 .x28).trans ((hr12 .x28 (by decide)).trans
        ((hr11 .x28 (by decide)).trans ((hr10 .x28).trans ((hr9 .x28 (by decide)).trans
          ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans
            ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans
              ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))))))))))))))
    have hx29_15 : s15.getReg .x29 = BitVec.ofNat 64 m :=
      (hr15 .x29).trans ((hr14 .x29 (by decide)).trans ((hr13 .x29).trans ((hr12 .x29 (by decide)).trans
        ((hr11 .x29 (by decide)).trans ((hr10 .x29).trans ((hr9 .x29 (by decide)).trans
          ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans
            ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans
              ((hr2 .x29 (by decide)).trans ((hr1 .x29).trans hx29))))))))))))))
    have hx5_15 : s15.getReg .x5 = BitVec.ofNat 64 (al.slotGenAddr t idx) :=
      (hr15 .x5).trans ((hr14 .x5 (by decide)).trans ((hr13 .x5).trans ((hr12 .x5 (by decide)).trans
        ((hr11 .x5 (by decide)).trans ((hr10 .x5).trans ((hr9 .x5 (by decide)).trans
          ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
            ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans
              ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))))))))))))
    have hx6_15 : s15.getReg .x6 = nz ||| BitVec.ofInt 64 ((slot hu_fin - cur hu_fin) / 2) :=
      (hr15 .x6).trans ((hr14 .x6 (by decide)).trans ((hr13 .x6).trans ((hr12 .x6 (by decide)).trans
        ((hr11 .x6 (by decide)).trans ((hr10 .x6).trans hx6_9_val)))))
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hx28f, hnzf, hdiff_f, havg_f⟩ :=
      ih (u + 1) s15 (nz ||| BitVec.ofInt 64 ((slot hu_fin - cur hu_fin) / 2)) (by omega)
        hpc15 hregs15 hx28_15 hx29_15 hx5_15 ((hr15 .x7).trans hx7_14) hx6_15 hslot15 hcur15
    have hmem_all : MemExcept s sf (OrAvgModFrom al u) :=
      hmem_step.trans (hmemf.mono fun a ha => by
        rcases ha with h | h
        · exact Or.inl (by simp only [InRange, AS18Layout.diffVecAddr] at h ⊢; omega)
        · exact Or.inr (by simp only [InRange, AS18Layout.avgVecAddr] at h ⊢; omega))
    have hr_a := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
    have hr_b := ((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo
      (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
      (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)
    refine ⟨sf, ((hr_a.thenDo hr_b).thenDo rf).mono (by omega) (by omega), hpcf, hregsf, hmem_all, hx28f, ?_, ?_, ?_⟩
    · rw [hnzf, bv64_or_eq_zero_iff,
          bv64_ofInt_eq_zero_iff (by have := abs_le.mp hsb; have := abs_le.mp hcb; omega)
            (by have := abs_le.mp hsb; have := abs_le.mp hcb; omega)]
      constructor
      · rintro ⟨⟨hnz0, hu0⟩, hrest⟩
        refine ⟨hnz0, fun w hw => ?_⟩
        by_cases hweq : w.val = u
        · have : w = hu_fin := Fin.ext hweq; subst this; exact hu0
        · exact hrest w (by omega)
      · rintro ⟨hnz0, hall⟩
        exact ⟨⟨hnz0, hall hu_fin (le_refl u)⟩, fun w hw => hall w (by omega)⟩
    · intro w hw
      by_cases hweq : w.val = u
      · have hwf : w = hu_fin := Fin.ext hweq; subst hwf
        rw [hmemf _ (by dsimp only [hu_fin]; have := hw_dv.1; unfold MEMORY_BYTES at this; omega)
              (by dsimp only [hu_fin]; rintro (h | h) <;> simp only [InRange, AS18Layout.diffVecAddr,
                AS18Layout.avgVecAddr, OFF_AS18_DIFF_VEC, OFF_AS18_AVG_VEC, AS18_BETA] at h <;> omega)]
        exact hdiff_15
      · exact hdiff_f w (by omega)
    · intro w hw
      by_cases hweq : w.val = u
      · have hwf : w = hu_fin := Fin.ext hweq; subst hwf
        rw [hmemf _ (by dsimp only [hu_fin]; have := hw_av.1; unfold MEMORY_BYTES at this; omega)
              (by dsimp only [hu_fin]; rintro (h | h) <;> simp only [InRange, AS18Layout.diffVecAddr,
                AS18Layout.avgVecAddr, OFF_AS18_DIFF_VEC, OFF_AS18_AVG_VEC, AS18_BETA] at h <;> omega)]
        exact havg_15
      · exact havg_f w (by omega)

-- =====================================================================
-- 8. `or_lad_next` (`2678..2710`): Scale `pi_over_s2` by `4871/4096`
-- =====================================================================

private theorem bv64_shr12_or_shl52 (a b : BitVec 64) :
    ((a >>> 12) ||| (b <<< 52)).toNat = a.toNat / 4096 + (b.toNat % 4096) * 2 ^ 52 := by
  have ha_lt : a.toNat < 2 ^ 64 := a.isLt
  have hb_lt : b.toNat < 2 ^ 64 := b.isLt
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
  have h1 : a.toNat >>> 12 = a.toNat / 4096 := by rw [Nat.shiftRight_eq_div_pow]
  have h2 : (b.toNat <<< 52) % 2 ^ 64 = (b.toNat % 4096) * 2 ^ 52 := by
    rw [Nat.shiftLeft_eq]
    have hsplit : b.toNat = b.toNat % 4096 + 4096 * (b.toNat / 4096) := (Nat.mod_add_div b.toNat 4096).symm
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul, show 4096 * (b.toNat / 4096) * 2 ^ 52 = (b.toNat / 4096) * 2 ^ 64 by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := Nat.mod_lt b.toNat (by decide : 0 < 4096); omega)]
  rw [h1, h2]
  exact nat_lor_mul_two_pow (a := a.toNat / 4096) (b := b.toNat % 4096) (k := 52) (by omega)

private theorem getU4_shr12 (w0 w1 w2 w3 : BitVec 64) :
    let w0' := (w0 >>> 12) ||| (w1 <<< 52)
    let w1' := (w1 >>> 12) ||| (w2 <<< 52)
    let w2' := (w2 >>> 12) ||| (w3 <<< 52)
    let w3' := w3 >>> 12
    w0'.toNat + 2 ^ 64 * (w1'.toNat + 2 ^ 64 * (w2'.toNat + 2 ^ 64 * w3'.toNat)) =
      (w0.toNat + 2 ^ 64 * (w1.toNat + 2 ^ 64 * (w2.toNat + 2 ^ 64 * w3.toNat))) / 4096 := by
  dsimp only
  rw [bv64_shr12_or_shl52 w0 w1, bv64_shr12_or_shl52 w1 w2, bv64_shr12_or_shl52 w2 w3,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h1 : ∀ x : Nat, x = x % 4096 + 4096 * (x / 4096) := fun x => (Nat.mod_add_div x 4096).symm
  have hw0 := Nat.mod_lt w0.toNat (by decide : 0 < 4096)
  have hq0 := h1 w0.toNat; have hq1 := h1 w1.toNat; have hq2 := h1 w2.toNat; have hq3 := h1 w3.toNat
  omega

theorem or_lad_next_spec {regions : MemoryRegions} {k inL outL : Nat}
    (al : AS18Layout regions k inL outL) (hk1 : 1 ≤ k) {pi lad : Nat}
    (hpi_b : pi * 4871 < 2 ^ (64 * 4)) (hlad : lad < AS18_ORACLE_LADDERS)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_lad_next))
    (hregs : FPRegs al.bl.lay s)
    (hpi : getU s al.piOverS2Addr 4 = pi)
    (hlad_s : rdW s (al.as18Base + OFF_AS18_LADDER) = BitVec.ofNat 64 lad) :
    ∃ sf : State, GuardedRunsLe regions s sf 600 700 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_or_lad_lp) ∧
      FPRegs al.bl.lay sf ∧
      MemExcept s sf (OrLadNextMod al) ∧
      getU sf al.piOverS2Addr 4 = oracleScalePi pi ∧
      rdW sf (al.as18Base + OFF_AS18_LADDER) = BitVec.ofNat 64 (lad + 1) := by
  have hlt_as18 := al.has18_lt
  have hpi_ok := al.piOverS2_ok
  have hw_lad := al.hdr_word_ok (w := 3) (by unfold AS18_HDR_WORDS; omega)
  have hw_p0 := hpi_ok.word (i := 0) (by decide)
  have hw_p1 := hpi_ok.word (i := 1) (by decide)
  have hw_p2 := hpi_ok.word (i := 2) (by decide)
  have hw_p3 := hpi_ok.word (i := 3) (by decide)
  have hwr_p0 := hpi_ok.toRead.word (i := 0) (by decide)
  have hwr_p1 := hpi_ok.toRead.word (i := 1) (by decide)
  have hwr_p2 := hpi_ok.toRead.word (i := 2) (by decide)
  have hwr_p3 := hpi_ok.toRead.word (i := 3) (by decide)
  -- 2678: call as18_get_base
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := call_as18_get_base al hk1 (idx := 2678)
    (by omega) hpc dec_2678
    (pc_jal_bwd (idx := 2678) (off := 2094140) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs
  have hregs1 := fpRegs_of_as18_get_base hr1 hregs
  -- 2679..2684: args for bi_mul_small(PI_OVER_S2, PI_OVER_S2, 4871, 4)
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_addi_nat_ex (regions := regions) (s := s1)
    (idx := 2679) (rd := .x10) (rs1 := .x0) (a := 0) (off := 1920) (by omega) hpc1 dec_2679 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_add_bv_ex (regions := regions) (s := s2)
    (idx := 2680) (rd := .x10) (rs1 := .x28) (rs2 := .x10) (by omega) hpc2 dec_2680 (by decide)
  have hx10_3_val : s3.getReg .x10 = BitVec.ofNat 64 al.piOverS2Addr := by
    rw [hx10_3, hr2 .x28 (by decide), hx28_1, hx10_2, ← BitVec.ofNat_add]; rfl
  obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_addi_nat_ex (regions := regions) (s := s3)
    (idx := 2681) (rd := .x11) (rs1 := .x10) (a := al.piOverS2Addr) (off := 0) (by omega) hpc3 dec_2681
    hx10_3_val (by decide) (by decide) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_lui_ex (regions := regions) (s := s4)
    (idx := 2682) (rd := .x12) (imm := (1 : BitVec 20)) (val := BitVec.ofNat 64 4096) (by omega) hpc4 dec_2682
    (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_addi_nat_ex (regions := regions) (s := s5)
    (idx := 2683) (rd := .x12) (rs1 := .x12) (a := 4096) (off := 775) (by omega) hpc5 dec_2683
    hx12_5 (by decide) (by decide) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx13_7, hr7⟩ := step_addi_nat_ex (regions := regions) (s := s6)
    (idx := 2684) (rd := .x13) (rs1 := .x0) (a := 0) (off := 4) (by omega) hpc6 dec_2684 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  have hm7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hregs7 : FPRegs al.bl.lay s7 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr7 r hnr.2.2.2).trans ((hr6 r hnr.2.2.1).trans ((hr5 r hnr.2.2.1).trans
      ((hr4 r hnr.2.1).trans ((hr3 r hnr.1).trans (hr2 r hnr.1)))))) hregs1
  -- 2685: call bi_mul_small
  obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (s := s7)
    (idx := 2685) (rd := .x1) (target := lbl_bi_mul_small) (off := (2089440 : BitVec 21))
    (by omega) hpc7 dec_2685
    (pc_jal_bwd (idx := 2685) (off := 2089440) (target := lbl_bi_mul_small) (by decide) (by decide) (by decide) (by decide))
    (by decide)
  obtain ⟨s9, r9, hpc9, hr9, hmem9, hmul9⟩ := run_bi_mul_small (regions := regions) (s := s8)
    (dst := al.piOverS2Addr) (pa := al.piOverS2Addr) (m := BitVec.ofNat 64 4871) (L2 := 4) (ret := 2686)
    hpi_ok hpi_ok.toRead (Or.inl rfl) (by decide) (by decide) hpc8 hx1_8
    (by rw [hr8 .x10 (by decide), hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide),
            hr4 .x10 (by decide), hx10_3_val])
    (by rw [hr8 .x11 (by decide), hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide), hx11_4]; simp)
    (by rw [hr8 .x12 (by decide), hr7 .x12 (by decide), hx12_6])
    (by rw [hr8 .x13 (by decide), hx13_7])
  have hregs9 : FPRegs al.bl.lay s9 := FPRegs.of_sregs (fun r hr =>
    (hr9 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
    (hr8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs7
  have hpi9 : getU s9 al.piOverS2Addr 4 = pi * 4871 := by
    rw [hmul9, getU_of_mem_eq (hm8.trans hm7_s), hpi, show (BitVec.ofNat 64 4871).toNat = 4871 by decide,
        Nat.mod_eq_of_lt hpi_b]
  -- 2686: call as18_get_base
  obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := call_as18_get_base al hk1 (idx := 2686)
    (by omega) hpc9 dec_2686
    (pc_jal_bwd (idx := 2686) (off := 2094108) (target := 1925) (by decide) (by decide) (by decide) (by decide)) hregs9
  have hregs10 := fpRegs_of_as18_get_base hr10 hregs9
  -- 2687..2688: x5 = piOverS2Addr
  obtain ⟨s11, r11, hpc11, hm11, hx5_11, hr11⟩ := step_addi_nat_ex (regions := regions) (s := s10)
    (idx := 2687) (rd := .x5) (rs1 := .x0) (a := 0) (off := 1920) (by omega) hpc10 dec_2687 (getReg_x0 _)
    (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_add_bv_ex (regions := regions) (s := s11)
    (idx := 2688) (rd := .x5) (rs1 := .x28) (rs2 := .x5) (by omega) hpc11 dec_2688 (by decide)
  have hx5_12_val : s12.getReg .x5 = BitVec.ofNat 64 al.piOverS2Addr := by
    rw [hx5_12, hr11 .x28 (by decide), hx28_10, hx5_11, ← BitVec.ofNat_add]; rfl
  have hm12_9 : s12.mem = s9.mem := hm12.trans (hm11.trans hm10)
  let w0 := rdW s9 (al.piOverS2Addr + 0)
  let w1 := rdW s9 (al.piOverS2Addr + 8)
  let w2 := rdW s9 (al.piOverS2Addr + 16)
  let w3 := rdW s9 (al.piOverS2Addr + 24)
  -- 2689..2694: w0' = (w0 >>> 12) ||| (w1 <<< 52)
  obtain ⟨s13, r13, hpc13, hm13, hx6_13, hr13⟩ := step_ld_ex (regions := regions) (s := s12)
    (idx := 2689) (rd := .x6) (addr := al.piOverS2Addr + 0) (by omega) hpc12 dec_2689
    (by rw [hx5_12_val, sext12_zero, BitVec.add_zero]; simp) hwr_p0.1 hwr_p0.2.1 hwr_p0.2.2 (by decide)
  have hx6_13_val : s13.getReg .x6 = w0 := by rw [hx6_13, rdW_of_mem_eq hm12_9]
  obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_ld_ex (regions := regions) (s := s13)
    (idx := 2690) (rd := .x7) (addr := al.piOverS2Addr + 8) (by omega) hpc13 dec_2690
    (by rw [hr13 .x5 (by decide), hx5_12_val, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl,
            bv64_add_sext12_nat (by decide)]) hwr_p1.1 hwr_p1.2.1 hwr_p1.2.2 (by decide)
  have hx7_14_val : s14.getReg .x7 = w1 := by rw [hx7_14, rdW_of_mem_eq (hm13.trans hm12_9)]
  obtain ⟨s15, r15, hpc15, hm15, hx6_15, hr15⟩ := step_srli_bv_or (regions := regions) (s := s14)
    (idx := 2691) (rd := .x6) (rs1 := .x6) (sh := 12) (by omega) hpc14 dec_2691 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx29_16, hr16⟩ := step_slli_bv_or (regions := regions) (s := s15)
    (idx := 2692) (rd := .x29) (rs1 := .x7) (sh := 52) (by omega) hpc15 dec_2692 (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx6_17, hr17⟩ := step_or_bv_or (regions := regions) (s := s16)
    (idx := 2693) (rd := .x6) (rs1 := .x6) (rs2 := .x29) (by omega) hpc16 dec_2693 (by decide)
  have hx6_17_val : s17.getReg .x6 = (w0 >>> 12) ||| (w1 <<< 52) := by
    rw [hx6_17, hr16 .x6 (by decide), hx6_15, hr14 .x6 (by decide), hx6_13_val,
        hx29_16, hr15 .x7 (by decide), hx7_14_val]; rfl
  have hx5_17 : s17.getReg .x5 = BitVec.ofNat 64 al.piOverS2Addr :=
    (hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans ((hr15 .x5 (by decide)).trans
      ((hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans hx5_12_val))))
  obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (regions := regions) (s := s17)
    (idx := 2694) (addr := al.piOverS2Addr + 0) (by omega) hpc17 dec_2694
    (by rw [hx5_17, sext12_zero, BitVec.add_zero]; simp) hw_p0.1 hw_p0.2.1 hw_p0.2.2
  have hm17_9 : s17.mem = s9.mem := hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans hm12_9))))
  -- 2695..2699: w1' = (w1 >>> 12) ||| (w2 <<< 52)
  obtain ⟨s19, r19, hpc19, hm19, hx6_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
    (idx := 2695) (rd := .x6) (addr := al.piOverS2Addr + 16) (by omega) hpc18 dec_2695
    (by rw [hr18 .x5, hx5_17, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl,
            bv64_add_sext12_nat (by decide)]) hwr_p2.1 hwr_p2.2.1 hwr_p2.2.2 (by decide)
  have hx6_19_val : s19.getReg .x6 = w2 := by
    rw [hx6_19, hfr18 _ (by have := hw_p2.1; unfold MEMORY_BYTES at this; omega) (by omega), rdW_of_mem_eq hm17_9]
  obtain ⟨s20, r20, hpc20, hm20, hx7_20, hr20⟩ := step_srli_bv_or (regions := regions) (s := s19)
    (idx := 2696) (rd := .x7) (rs1 := .x7) (sh := 12) (by omega) hpc19 dec_2696 (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx29_21, hr21⟩ := step_slli_bv_or (regions := regions) (s := s20)
    (idx := 2697) (rd := .x29) (rs1 := .x6) (sh := 52) (by omega) hpc20 dec_2697 (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx7_22, hr22⟩ := step_or_bv_or (regions := regions) (s := s21)
    (idx := 2698) (rd := .x7) (rs1 := .x7) (rs2 := .x29) (by omega) hpc21 dec_2698 (by decide)
  have hx7_18 : s18.getReg .x7 = w1 :=
    (hr18 .x7).trans ((hr17 .x7 (by decide)).trans ((hr16 .x7 (by decide)).trans ((hr15 .x7 (by decide)).trans hx7_14_val)))
  have hx7_22_val : s22.getReg .x7 = (w1 >>> 12) ||| (w2 <<< 52) := by
    rw [hx7_22, hr21 .x7 (by decide), hx7_20, hr19 .x7 (by decide), hx7_18,
        hx29_21, hr20 .x6 (by decide), hx6_19_val]; rfl
  have hx5_22 : s22.getReg .x5 = BitVec.ofNat 64 al.piOverS2Addr :=
    (hr22 .x5 (by decide)).trans ((hr21 .x5 (by decide)).trans ((hr20 .x5 (by decide)).trans
      ((hr19 .x5 (by decide)).trans ((hr18 .x5).trans hx5_17))))
  obtain ⟨s23, r23, hpc23, hwr23, hfr23, hr23⟩ := step_sd_ex (regions := regions) (s := s22)
    (idx := 2699) (addr := al.piOverS2Addr + 8) (by omega) hpc22 dec_2699
    (by rw [hx5_22, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl,
            bv64_add_sext12_nat (by decide)]) hw_p1.1 hw_p1.2.1 hw_p1.2.2
  have hm22_18 : s22.mem = s18.mem := hm22.trans (hm21.trans (hm20.trans hm19))
  -- 2700..2704: w2' = (w2 >>> 12) ||| (w3 <<< 52)
  obtain ⟨s24, r24, hpc24, hm24, hx7_24, hr24⟩ := step_ld_ex (regions := regions) (s := s23)
    (idx := 2700) (rd := .x7) (addr := al.piOverS2Addr + 24) (by omega) hpc23 dec_2700
    (by rw [hr23 .x5, hx5_22, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl,
            bv64_add_sext12_nat (by decide)]) hwr_p3.1 hwr_p3.2.1 hwr_p3.2.2 (by decide)
  have hx7_24_val : s24.getReg .x7 = w3 := by
    rw [hx7_24, hfr23 _ (by have := hw_p3.1; unfold MEMORY_BYTES at this; omega) (by omega),
        rdW_of_mem_eq hm22_18, hfr18 _ (by have := hw_p3.1; unfold MEMORY_BYTES at this; omega) (by omega),
        rdW_of_mem_eq hm17_9]
  obtain ⟨s25, r25, hpc25, hm25, hx6_25, hr25⟩ := step_srli_bv_or (regions := regions) (s := s24)
    (idx := 2701) (rd := .x6) (rs1 := .x6) (sh := 12) (by omega) hpc24 dec_2701 (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx29_26, hr26⟩ := step_slli_bv_or (regions := regions) (s := s25)
    (idx := 2702) (rd := .x29) (rs1 := .x7) (sh := 52) (by omega) hpc25 dec_2702 (by decide)
  obtain ⟨s27, r27, hpc27, hm27, hx6_27, hr27⟩ := step_or_bv_or (regions := regions) (s := s26)
    (idx := 2703) (rd := .x6) (rs1 := .x6) (rs2 := .x29) (by omega) hpc26 dec_2703 (by decide)
  have hx6_23 : s23.getReg .x6 = w2 :=
    (hr23 .x6).trans ((hr22 .x6 (by decide)).trans ((hr21 .x6 (by decide)).trans ((hr20 .x6 (by decide)).trans hx6_19_val)))
  have hx6_27_val : s27.getReg .x6 = (w2 >>> 12) ||| (w3 <<< 52) := by
    rw [hx6_27, hr26 .x6 (by decide), hx6_25, hr24 .x6 (by decide), hx6_23,
        hx29_26, hr25 .x7 (by decide), hx7_24_val]; rfl
  have hx5_27 : s27.getReg .x5 = BitVec.ofNat 64 al.piOverS2Addr :=
    (hr27 .x5 (by decide)).trans ((hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans
      ((hr24 .x5 (by decide)).trans ((hr23 .x5).trans hx5_22))))
  obtain ⟨s28, r28, hpc28, hwr28, hfr28, hr28⟩ := step_sd_ex (regions := regions) (s := s27)
    (idx := 2704) (addr := al.piOverS2Addr + 16) (by omega) hpc27 dec_2704
    (by rw [hx5_27, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl,
            bv64_add_sext12_nat (by decide)]) hw_p2.1 hw_p2.2.1 hw_p2.2.2
  have hm27_23 : s27.mem = s23.mem := hm27.trans (hm26.trans (hm25.trans hm24))
  -- 2705..2706: w3' = w3 >>> 12
  obtain ⟨s29, r29, hpc29, hm29, hx7_29, hr29⟩ := step_srli_bv_or (regions := regions) (s := s28)
    (idx := 2705) (rd := .x7) (rs1 := .x7) (sh := 12) (by omega) hpc28 dec_2705 (by decide)
  have hx7_29_val : s29.getReg .x7 = w3 >>> 12 := by
    rw [hx7_29, hr28 .x7, hr27 .x7 (by decide), hr26 .x7 (by decide), hr25 .x7 (by decide), hx7_24_val]; rfl
  obtain ⟨s30, r30, hpc30, hwr30, hfr30, hr30⟩ := step_sd_ex (regions := regions) (s := s29)
    (idx := 2706) (addr := al.piOverS2Addr + 24) (by omega) hpc29 dec_2706
    (by rw [hr29 .x5 (by decide), hr28 .x5, hx5_27, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl,
            bv64_add_sext12_nat (by decide)]) hw_p3.1 hw_p3.2.1 hw_p3.2.2
  -- 2707..2710: ladder += 1; jump to lbl_or_lad_lp
  have hx28_30 : s30.getReg .x28 = BitVec.ofNat 64 al.as18Base :=
    (hr30 .x28).trans ((hr29 .x28 (by decide)).trans ((hr28 .x28).trans ((hr27 .x28 (by decide)).trans
      ((hr26 .x28 (by decide)).trans ((hr25 .x28 (by decide)).trans ((hr24 .x28 (by decide)).trans
        ((hr23 .x28).trans ((hr22 .x28 (by decide)).trans ((hr21 .x28 (by decide)).trans
          ((hr20 .x28 (by decide)).trans ((hr19 .x28 (by decide)).trans ((hr18 .x28).trans
            ((hr17 .x28 (by decide)).trans ((hr16 .x28 (by decide)).trans ((hr15 .x28 (by decide)).trans
              ((hr14 .x28 (by decide)).trans ((hr13 .x28 (by decide)).trans ((hr12 .x28 (by decide)).trans
                ((hr11 .x28 (by decide)).trans hx28_10)))))))))))))))))))
  have hmem30_s : MemExcept s s30 (fun a => InRange a al.piOverS2Addr (al.piOverS2Addr + 8 * 4)) := by
    have hm_9 : MemExcept s s9 (fun a => InRange a al.piOverS2Addr (al.piOverS2Addr + 8 * 4)) :=
      (MemExcept.of_mem_eq (hm8.trans hm7_s) _).trans (MemExcept.of_memOnlyIn_range hmem9)
    have hm_18 : MemExcept s9 s18 (fun a => InRange a al.piOverS2Addr (al.piOverS2Addr + 8 * 4)) :=
      (MemExcept.of_mem_eq hm17_9 _).trans fun a ha hnot =>
        hfr18 a ha (fun heq => hnot (by subst heq; simp only [InRange]; omega))
    have hm_23 : MemExcept s18 s23 (fun a => InRange a al.piOverS2Addr (al.piOverS2Addr + 8 * 4)) :=
      (MemExcept.of_mem_eq hm22_18 _).trans fun a ha hnot =>
        hfr23 a ha (fun heq => hnot (by subst heq; simp only [InRange]; omega))
    have hm_28 : MemExcept s23 s28 (fun a => InRange a al.piOverS2Addr (al.piOverS2Addr + 8 * 4)) :=
      (MemExcept.of_mem_eq hm27_23 _).trans fun a ha hnot =>
        hfr28 a ha (fun heq => hnot (by subst heq; simp only [InRange]; omega))
    have hm_30 : MemExcept s28 s30 (fun a => InRange a al.piOverS2Addr (al.piOverS2Addr + 8 * 4)) :=
      (MemExcept.of_mem_eq hm29 _).trans fun a ha hnot =>
        hfr30 a ha (fun heq => hnot (by subst heq; simp only [InRange]; omega))
    exact hm_9.trans (hm_18.trans (hm_23.trans (hm_28.trans hm_30)))
  obtain ⟨s31, r31, hpc31, hm31, hx5_31, hr31⟩ := step_ld_ex (regions := regions) (s := s30)
    (idx := 2707) (rd := .x5) (addr := al.as18Base + 24) (by omega) hpc30 dec_2707
    (by rw [hx28_30, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    hw_lad.toRead.1 hw_lad.toRead.2.1 hw_lad.toRead.2.2 (by decide)
  have hx5_31_val : s31.getReg .x5 = BitVec.ofNat 64 lad := by
    rw [hx5_31, hmem30_s _ (by have := hw_lad.1; unfold MEMORY_BYTES at this; omega)
          (by simp only [InRange, AS18Layout.piOverS2Addr, OFF_AS18_PI_OVER_S2]; omega)]
    exact hlad_s
  obtain ⟨s32, r32, hpc32, hm32, hx5_32, hr32⟩ := step_addi_nat_ex (regions := regions) (s := s31)
    (idx := 2708) (rd := .x5) (rs1 := .x5) (a := lad) (off := 1) (by omega) hpc31 dec_2708 hx5_31_val
    (by decide) (by decide) (by decide)
  obtain ⟨s33, r33, hpc33, hwr33, hfr33, hr33⟩ := step_sd_ex (regions := regions) (s := s32)
    (idx := 2709) (addr := al.as18Base + 24) (by omega) hpc32 dec_2709
    (by rw [hr32 .x28 (by decide), hr31 .x28 (by decide), hx28_30,
            show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    hw_lad.1 hw_lad.2.1 hw_lad.2.2
  obtain ⟨s34, r34, hpc34, hm34, hr34⟩ := step_j_ex (regions := regions) (s := s33)
    (idx := 2710) (target := 2561) (off := (2096556 : BitVec 21)) (by omega) hpc33 dec_2710
    (pc_jal_bwd (idx := 2710) (off := 2096556) (target := 2561) (by decide) (by decide) (by decide) (by decide))
  have hregs34 : FPRegs al.bl.lay s34 := FPRegs.of_sregs (fun r hr =>
    have hnr : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x29 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    (hr34 r).trans ((hr33 r).trans ((hr32 r hnr.1).trans ((hr31 r hnr.1).trans ((hr30 r).trans
      ((hr29 r hnr.2.2.1).trans ((hr28 r).trans ((hr27 r hnr.2.1).trans ((hr26 r hnr.2.2.2).trans
        ((hr25 r hnr.2.1).trans ((hr24 r hnr.2.2.1).trans ((hr23 r).trans ((hr22 r hnr.2.2.1).trans
          ((hr21 r hnr.2.2.2).trans ((hr20 r hnr.2.2.1).trans ((hr19 r hnr.2.1).trans ((hr18 r).trans
            ((hr17 r hnr.2.1).trans ((hr16 r hnr.2.2.2).trans ((hr15 r hnr.2.1).trans
              ((hr14 r hnr.2.2.1).trans ((hr13 r hnr.2.1).trans ((hr12 r hnr.1).trans
                (hr11 r hnr.1)))))))))))))))))))))))) hregs10
  have hmem_all : MemExcept s s34 (OrLadNextMod al) :=
    (hmem30_s.mono fun a ha => Or.inl ha).trans (MemExcept.trans (MemExcept.of_mem_eq (hm32.trans hm31) _)
      (MemExcept.trans (fun a ha hnot => hfr33 a ha (fun heq => hnot (Or.inr (by subst heq; rfl))))
        (MemExcept.of_mem_eq hm34 _)))
  have hpi34 : getU s34 al.piOverS2Addr 4 = oracleScalePi pi := by
    have hrw : ∀ j < 4, rdW s34 (al.piOverS2Addr + 8 * j) = rdW s30 (al.piOverS2Addr + 8 * j) := fun j hj => by
      rw [rdW_of_mem_eq hm34, hfr33 _ (by have := (hpi_ok.word hj).1; unfold MEMORY_BYTES at this; omega)
            (by simp only [AS18Layout.piOverS2Addr, OFF_AS18_PI_OVER_S2] at *; omega),
          rdW_of_mem_eq (hm32.trans hm31)]
    rw [getU_of_rdW_eq hrw]
    have h0 : rdW s30 (al.piOverS2Addr + 0) = (w0 >>> 12) ||| (w1 <<< 52) := by
      have hp0_lt : al.piOverS2Addr + 0 < 2 ^ 64 := by have := hw_p0.1; unfold MEMORY_BYTES at this; omega
      rw [hfr30 _ hp0_lt (by omega), rdW_of_mem_eq hm29, hfr28 _ hp0_lt (by omega),
          rdW_of_mem_eq hm27_23, hfr23 _ hp0_lt (by omega), rdW_of_mem_eq hm22_18, hwr18, hx6_17_val]
    have h1 : rdW s30 (al.piOverS2Addr + 8) = (w1 >>> 12) ||| (w2 <<< 52) := by
      have hp1_lt : al.piOverS2Addr + 8 < 2 ^ 64 := by have := hw_p1.1; unfold MEMORY_BYTES at this; omega
      rw [hfr30 _ hp1_lt (by omega), rdW_of_mem_eq hm29, hfr28 _ hp1_lt (by omega),
          rdW_of_mem_eq hm27_23, hwr23, hx7_22_val]
    have h2 : rdW s30 (al.piOverS2Addr + 16) = (w2 >>> 12) ||| (w3 <<< 52) := by
      have hp2_lt : al.piOverS2Addr + 16 < 2 ^ 64 := by have := hw_p2.1; unfold MEMORY_BYTES at this; omega
      rw [hfr30 _ hp2_lt (by omega), rdW_of_mem_eq hm29, hwr28, hx6_27_val]
    have h3 : rdW s30 (al.piOverS2Addr + 24) = w3 >>> 12 := by
      rw [hwr30, hx7_29_val]
    have hget30 : getU s30 al.piOverS2Addr 4 =
        (rdW s30 (al.piOverS2Addr + 0)).toNat + 2 ^ 64 * ((rdW s30 (al.piOverS2Addr + 8)).toNat +
          2 ^ 64 * ((rdW s30 (al.piOverS2Addr + 16)).toNat + 2 ^ 64 * (rdW s30 (al.piOverS2Addr + 24)).toNat)) := by
      simp only [getU, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      ring
    have hget9 : getU s9 al.piOverS2Addr 4 =
        w0.toNat + 2 ^ 64 * (w1.toNat + 2 ^ 64 * (w2.toNat + 2 ^ 64 * w3.toNat)) := by
      simp only [getU, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, w0, w1, w2, w3]
      ring
    rw [hget30, h0, h1, h2, h3, getU4_shr12, ← hget9, hpi9]; rfl
  have hr_a := ((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo r9)
  have hr_b := ((((((((r10.thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
    (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
    (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18))
  have hr_c := ((((((((GuardedRunsLe.of_exact r19).thenDo (GuardedRunsLe.of_exact r20)).thenDo
    (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
    (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26))
  have hr_d := ((((((((GuardedRunsLe.of_exact r27).thenDo (GuardedRunsLe.of_exact r28)).thenDo
    (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
    (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)).thenDo (GuardedRunsLe.of_exact r34))
  exact ⟨s34, (((hr_a.thenDo hr_b).thenDo hr_c).thenDo hr_d).mono (by decide) (by decide),
    hpc34, hregs34, hmem_all, hpi34,
    by rw [show al.as18Base + OFF_AS18_LADDER = al.as18Base + 24 from rfl, rdW_of_mem_eq hm34, hwr33, hx5_32]⟩

end HermiteSVP.Gen
