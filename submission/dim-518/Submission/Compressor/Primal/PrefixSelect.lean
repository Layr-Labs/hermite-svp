import Submission.Compressor.Primal.Log2BinSq

/-!
# Relocatable RV64IM Exact Cross-Multiplication `prefixSelectCode`

100% relocatable over abstract `(image : Image)` and `(base : Nat)` via `SliceAt`:
- `prefixSelectCode` (71 instrs, callable): embeds `intLog2BinSqCore` at offset `9` with
  ZERO memory writes (`s'.mem = s.mem`) and exact 64-bit unsigned cross-multiplication
  `cur_sum * best_k < best_sum * j`.
- `prefixSelect_spec`: returns `k ∈ [1, t]` minimizing average 24-bit fixed-point `log2`.
- `prefixSelect_geoMean_bound`: proves exact near-optimality
  `prefixGeoMean r k ≤ 2^((2^(-24) + 2^(-60))/2) * √((1 + ε_D) / (1 - ε_D)) * prefixGeoMean r j`.
-/

namespace Compressor.Primal

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Pure-Nat Reference & Invariant for `prefix_select`
-- =====================================================================

/-- Pure-Nat reference for `prefix_select`: scans `j = 1 .. t`, updating `(best_k, best_sum)`
strictly when `cur_sum * best_k < best_sum * j` (ties broken by smallest `k`). -/
def prefixSelectLoop (logs : Nat → Nat) : Nat → Nat × Nat × Nat
  | 0 => (1, logs 0, 0)
  | 1 => (1, logs 0, logs 0)
  | j + 1 =>
    let prev := prefixSelectLoop logs j
    let cur_sum := prev.2.2 + logs j
    if cur_sum * prev.1 < prev.2.1 * (j + 1) then (j + 1, cur_sum, cur_sum)
    else (prev.1, prev.2.1, cur_sum)

/-- Selected prefix rank `k ∈ [1, t]` from `prefixSelectLoop`. -/
def prefixSelectRef (logs : Nat → Nat) (t : Nat) : Nat := (prefixSelectLoop logs t).1

/-- Prefix sum of `logs` over `0 .. j - 1`. -/
def prefixLogSum (logs : Nat → Nat) (j : Nat) : Nat := ∑ i ∈ Finset.range j, logs i

/-- Invariant theorem for `prefixSelectLoop`: exact range `1 ≤ best_k ≤ j`, exact sums,
and global cross-multiplication minimality over all `1 ≤ m ≤ j`. -/
theorem prefixSelectLoop_inv (logs : Nat → Nat) :
    ∀ j, 1 ≤ j →
      let res := prefixSelectLoop logs j
      1 ≤ res.1 ∧ res.1 ≤ j ∧ res.2.2 = prefixLogSum logs j ∧ res.2.1 = prefixLogSum logs res.1 ∧
      ∀ m, 1 ≤ m → m ≤ j → prefixLogSum logs res.1 * m ≤ prefixLogSum logs m * res.1 := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      simp only [Nat.zero_add, prefixSelectLoop, prefixLogSum]
      exact ⟨le_rfl, le_rfl, (Finset.sum_range_one _).symm, (Finset.sum_range_one _).symm,
        fun m hm1 hmj => by
          have hm : m = 1 := by omega
          subst hm; exact le_rfl⟩
    | succ j' =>
      obtain ⟨hbk1, hbkle, hcur, hbest, hmin⟩ := ih (by omega)
      set res := prefixSelectLoop logs (j' + 1)
      have hsum_succ : prefixLogSum logs (j' + 2) = res.2.2 + logs (j' + 1) := by
        unfold prefixLogSum; rw [Finset.sum_range_succ]; exact congrArg (· + logs (j' + 1)) hcur.symm
      have hstep_eq : prefixSelectLoop logs (j' + 2) =
          if (res.2.2 + logs (j' + 1)) * res.1 < res.2.1 * (j' + 2) then (j' + 2, res.2.2 + logs (j' + 1), res.2.2 + logs (j' + 1))
          else (res.1, res.2.1, res.2.2 + logs (j' + 1)) := rfl
      by_cases hlt : (res.2.2 + logs (j' + 1)) * res.1 < res.2.1 * (j' + 2)
      · rw [show j' + 1 + 1 = j' + 2 from rfl, hstep_eq, ite_eq_left hlt]
        refine ⟨by omega, le_rfl, hsum_succ.symm, hsum_succ.symm, fun m hm1 hmle => ?_⟩
        by_cases hmeq : m = j' + 2
        · subst hmeq; exact le_rfl
        · have hm_prev := hmin m hm1 (by omega); rw [← hbest] at hm_prev
          have h1 : (prefixLogSum logs (j' + 2) * m) * res.1 ≤ (prefixLogSum logs m * (j' + 2)) * res.1 := by
            have hlt' : prefixLogSum logs (j' + 2) * res.1 ≤ res.2.1 * (j' + 2) := by rw [hsum_succ]; omega
            calc prefixLogSum logs (j' + 2) * m * res.1 = (prefixLogSum logs (j' + 2) * res.1) * m := by ring
              _ ≤ (res.2.1 * (j' + 2)) * m := Nat.mul_le_mul_right m hlt'
              _ = (res.2.1 * m) * (j' + 2) := by ring
              _ ≤ (prefixLogSum logs m * res.1) * (j' + 2) := Nat.mul_le_mul_right _ hm_prev
              _ = prefixLogSum logs m * (j' + 2) * res.1 := by ring
          exact Nat.le_of_mul_le_mul_right h1 (by omega)
      · rw [show j' + 1 + 1 = j' + 2 from rfl, hstep_eq, ite_eq_right hlt]
        refine ⟨hbk1, by omega, hsum_succ.symm, hbest, fun m hm1 hmle => ?_⟩
        by_cases hmeq : m = j' + 2
        · subst hmeq; rw [hsum_succ, ← hbest]; exact Nat.le_of_not_lt hlt
        · exact hmin m hm1 (by omega)

-- =====================================================================
-- Section 2: Relocatable `prefixSelectCode` (71 instrs) & Chunked Proofs
-- =====================================================================

def psPreCode : List Instruction :=
  [ .base (.ADDI .x13 .x11 (0 : BitVec 12))            -- 0:  x13 = t
  , .base (.ADDI .x11 .x12 (0 : BitVec 12))            -- 1:  x11 = L_D
  , .base (.ADDI .x12 .x10 (0 : BitVec 12))            -- 2:  x12 = cur_ptr = D_ptr
  , .base (.ADDI .x14 .x0  (1 : BitVec 12))            -- 3:  x14 = j = 1
  , .base (.ADDI .x15 .x0  (0 : BitVec 12))            -- 4:  x15 = cur_sum = 0
  , .base (.ADDI .x16 .x0  (1 : BitVec 12))            -- 5:  x16 = best_k = 1
  , .base (.ADDI .x17 .x0  (0 : BitVec 12))            -- 6:  x17 = best_sum = 0
  , .base (.BLTU .x13 .x14 (relBranchOff 7 69))        -- 7:  if t < j goto 69
  , .base (.ADDI .x10 .x12 (0 : BitVec 12))            -- 8:  x10 = cur_ptr
  ]

def psPostCode : List Instruction :=
  [ .base (.ADD  .x15 .x15 .x10)                       -- 57 (0): cur_sum += log_{j-1}
  , .base (.ADDI .x5  .x0  (1 : BitVec 12))            -- 58 (1): 1
  , .base (.BEQ  .x14 .x5  (relBranchOff 59 63))       -- 59 (2): if j == 1 goto 63
  , .base (.MUL  .x5  .x15 .x16)                       -- 60 (3): cur_sum * best_k
  , .base (.MUL  .x6  .x17 .x14)                       -- 61 (4): best_sum * j
  , .base (.BGEU .x5  .x6  (relBranchOff 62 65))       -- 62 (5): if cur_sum*best_k >= best_sum*j skip
  , .base (.ADDI .x16 .x14 (0 : BitVec 12))            -- 63 (6): best_k = j
  , .base (.ADDI .x17 .x15 (0 : BitVec 12))            -- 64 (7): best_sum = cur_sum
  , .base (.SLLI .x5  .x11 (3#6))                      -- 65 (8): 8 * L_D
  , .base (.ADD  .x12 .x12 .x5)                        -- 66 (9): cur_ptr += 8 * L_D
  , .base (.ADDI .x14 .x14 (1 : BitVec 12))            -- 67 (10): j++
  , .base (.JAL  .x0  (relJalOff 68 7))                -- 68 (11): goto 7
  , .base (.ADDI .x10 .x16 (0 : BitVec 12))            -- 69 (12): a0 = best_k
  , .base (.JALR .x0  .x1  (0 : BitVec 12))            -- 70 (13): ret
  ]

/-- Relocatable 71-instruction RV64IM `prefix_select` routine:
Inputs: `x10 = D_ptr`, `x11 = t`, `x12 = L_D`.
Output: `x10 = BitVec.ofNat 64 (prefixSelectRef logs t)`.
ZERO memory writes (`s'.mem = s.mem`); preserves ALL `IsCalleeSaved`. -/
def prefixSelectCode : List Instruction := psPreCode ++ intLog2BinSqCore ++ psPostCode

theorem psPreCode_length : psPreCode.length = 9 := rfl
theorem psPostCode_length : psPostCode.length = 14 := rfl
theorem intLog2BinSqCore_len' : intLog2BinSqCore.length = 48 := rfl

theorem prefixSelectCode_length : prefixSelectCode.length = 71 := by
  unfold prefixSelectCode
  simp only [List.length_append, psPreCode_length, intLog2BinSqCore_len', psPostCode_length]

theorem prefixSelectCode_encodable : prefixSelectCode.all isEncodable = true := by
  unfold prefixSelectCode
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨by decide, intLog2BinSqCore_encodable⟩, by decide⟩

private theorem fetch_ps {image : Image} {base subOff k a : Nat} {sub : List Instruction}
    {instr : Instruction} {s : State}
    (hsl : SliceAt image (base + subOff) sub) (hk : k < sub.length)
    (hins : sub[k] = instr) (heq : a = base + (subOff + k)) (hpc : s.pc = pcAt a) :
    fetch image s = some instr :=
  hsl.fetch_eq hk hins (by rw [hpc, heq, Nat.add_assoc])

private theorem sl_ps_pre {image base} (h : SliceAt image base prefixSelectCode) :
    SliceAt image (base + 0) psPreCode := by
  simpa only [Nat.add_zero] using h.left.left

private theorem sl_ps_log {image base} (h : SliceAt image base prefixSelectCode) :
    SliceAt image (base + 9) intLog2BinSqCore := by
  have h1 := h.left.right; rwa [psPreCode_length] at h1

private theorem sl_ps_post {image base} (h : SliceAt image base prefixSelectCode) :
    SliceAt image (base + 57) psPostCode := by
  have h1 := h.right; rwa [List.length_append, psPreCode_length, intLog2BinSqCore_len'] at h1

/-- Helper tail (`65..68` in `prefixSelectCode`): `cur_ptr += 8 * L_D; j++; goto 7`. -/
private theorem prefixSelect_tail_step {regions : MemoryRegions} {image : Image}
    {base D_ptr t L_D idx bk bs cs : Nat} {s0 u : State}
    (hslice : SliceAt image base prefixSelectCode) (_ht : t ≤ 2048) (hLD : L_D ≤ 2048) (_hidx : idx < t)
    (hpcu : u.pc = pcAt (base + 65)) (hmu : u.mem = s0.mem)
    (hu11 : u.getReg .x11 = BitVec.ofNat 64 L_D)
    (hu12 : u.getReg .x12 = BitVec.ofNat 64 (D_ptr + 8 * (idx * L_D)))
    (hu13 : u.getReg .x13 = BitVec.ofNat 64 t) (hu14 : u.getReg .x14 = BitVec.ofNat 64 (idx + 1))
    (hu15 : u.getReg .x15 = BitVec.ofNat 64 cs) (hu16 : u.getReg .x16 = BitVec.ofNat 64 bk)
    (hu17 : u.getReg .x17 = BitVec.ofNat 64 bs) (hucs : ∀ r, IsCalleeSaved r → u.getReg r = s0.getReg r) :
    ∃ sf : State, GuardedRuns regions image u sf 4 4 ∧ sf.pc = pcAt (base + 7) ∧ sf.mem = s0.mem ∧
      sf.getReg .x11 = BitVec.ofNat 64 L_D ∧ sf.getReg .x12 = BitVec.ofNat 64 (D_ptr + 8 * ((idx + 1) * L_D)) ∧
      sf.getReg .x13 = BitVec.ofNat 64 t ∧ sf.getReg .x14 = BitVec.ofNat 64 (idx + 2) ∧
      sf.getReg .x15 = BitVec.ofNat 64 cs ∧ sf.getReg .x16 = BitVec.ofNat 64 bk ∧
      sf.getReg .x17 = BitVec.ofNat 64 bs ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  have hsl := sl_ps_post hslice
  obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_slli_ex (regions := regions) (fetch_ps hsl (k := 8) (by decide) rfl (by omega) hpcu) hpcu (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx12_u2, hru2⟩ := step_add_ex (regions := regions) (fetch_ps hsl (k := 9) (by decide) rfl (by omega) hpcu1) hpcu1 (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx14_u3, hru3⟩ := step_addi_nat_ex (regions := regions) (fetch_ps hsl (k := 10) (by decide) rfl (by omega) hpcu2) hpcu2 (by decide) ((hru2 .x14 (by decide)).trans ((hru1 .x14 (by decide)).trans hu14)) (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ := step_j_ex (regions := regions) (fetch_ps hsl (k := 11) (by decide) rfl (by omega) hpcu3) hpcu3 (pcAt_jl base (by omega) (by decide) (by decide))
  refine ⟨u4, ((ru1.thenDo ru2).thenDo ru3).thenDo ru4, hpcu4, hmu4.trans (hmu3.trans (hmu2.trans (hmu1.trans hmu))),
    (hru4 .x11).trans ((hru3 .x11 (by decide)).trans ((hru2 .x11 (by decide)).trans ((hru1 .x11 (by decide)).trans hu11))), ?_,
    (hru4 .x13).trans ((hru3 .x13 (by decide)).trans ((hru2 .x13 (by decide)).trans ((hru1 .x13 (by decide)).trans hu13))),
    (hru4 .x14).trans hx14_u3,
    (hru4 .x15).trans ((hru3 .x15 (by decide)).trans ((hru2 .x15 (by decide)).trans ((hru1 .x15 (by decide)).trans hu15))),
    (hru4 .x16).trans ((hru3 .x16 (by decide)).trans ((hru2 .x16 (by decide)).trans ((hru1 .x16 (by decide)).trans hu16))),
    (hru4 .x17).trans ((hru3 .x17 (by decide)).trans ((hru2 .x17 (by decide)).trans ((hru1 .x17 (by decide)).trans hu17))),
    fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x12 ∧ r ≠ .x14 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hru4 r).trans ((hru3 r hne.2.2).trans ((hru2 r hne.2.1).trans ((hru1 r hne.1).trans (hucs r hr))))⟩
  rw [hru4 .x12, hru3 .x12 (by decide), hx12_u2, hru1 .x12 (by decide), hu12, hx5_u1, hu11, slli3_eq_mul8' (by omega), bv64_add]
  congr 1; rw [Nat.succ_mul idx L_D]; ring

/-- Helper comparison & update (`59..68` for `idx ≥ 1`) in `prefixSelectCode`,
parameterized over an abstract `logs : Nat → Nat` so the kernel never unfolds `binSqIter 24`. -/
private theorem prefixSelect_cmp_step {regions : MemoryRegions} {image : Image}
    {base D_ptr t L_D idx : Nat} {logs : Nat → Nat} {s0 t5 : State}
    (hslice : SliceAt image base prefixSelectCode) (ht : t ≤ 2048) (hLD : L_D ≤ 2048)
    (hlog_bound : ∀ i, i < t → logs i < 2 ^ 42) (hidx_pos : 1 ≤ idx) (hidx : idx < t)
    (hpct5 : t5.pc = pcAt (base + 59)) (hmt5 : t5.mem = s0.mem)
    (hx5_5 : t5.getReg .x5 = 1#64) (ht5_11 : t5.getReg .x11 = BitVec.ofNat 64 L_D)
    (ht5_12 : t5.getReg .x12 = BitVec.ofNat 64 (D_ptr + 8 * (idx * L_D)))
    (ht5_13 : t5.getReg .x13 = BitVec.ofNat 64 t) (ht5_14 : t5.getReg .x14 = BitVec.ofNat 64 (idx + 1))
    (hcur_new : t5.getReg .x15 = BitVec.ofNat 64 ((prefixSelectLoop logs idx).2.2 + logs idx))
    (ht5_16 : t5.getReg .x16 = BitVec.ofNat 64 (prefixSelectLoop logs idx).1)
    (ht5_17 : t5.getReg .x17 = BitVec.ofNat 64 (prefixSelectLoop logs idx).2.1)
    (ht5_cs : ∀ r, IsCalleeSaved r → t5.getReg r = s0.getReg r) :
    let nxt := prefixSelectLoop logs (idx + 1)
    ∃ sf : State, GuardedRunsLe regions image t5 sf 10 12 ∧ sf.pc = pcAt (base + 7) ∧ sf.mem = s0.mem ∧
      sf.getReg .x11 = BitVec.ofNat 64 L_D ∧ sf.getReg .x12 = BitVec.ofNat 64 (D_ptr + 8 * ((idx + 1) * L_D)) ∧
      sf.getReg .x13 = BitVec.ofNat 64 t ∧ sf.getReg .x14 = BitVec.ofNat 64 (idx + 2) ∧
      sf.getReg .x15 = BitVec.ofNat 64 nxt.2.2 ∧ sf.getReg .x16 = BitVec.ofNat 64 nxt.1 ∧
      sf.getReg .x17 = BitVec.ofNat 64 nxt.2.1 ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  dsimp only
  have hsl := sl_ps_post hslice
  have hsum_bound : ∀ m, m ≤ t → prefixLogSum logs m < m * 2 ^ 42 + 1 := fun m hm => by
    unfold prefixLogSum; induction m with
    | zero => rw [Finset.sum_range_zero]; omega
    | succ m' ih => rw [Finset.sum_range_succ, Nat.succ_mul]; have := ih (by omega); have := hlog_bound m' (by omega); omega
  obtain ⟨hbk1, hbkle, hcur_eq, hbest_eq, _⟩ := prefixSelectLoop_inv logs idx hidx_pos
  set prev := prefixSelectLoop logs idx
  have hne1 : t5.getReg .x14 ≠ t5.getReg .x5 := by
    rw [ht5_14, hx5_5]; intro h; have := congrArg BitVec.toNat h
    rw [bv64_toNat_eq (by omega), show (1#64).toNat = 1 from rfl] at this; omega
  obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_beq_nt_ex (regions := regions) (fetch_ps hsl (k := 2) (by decide) rfl (by omega) hpct5) hpct5 hne1
  obtain ⟨t7, rt7, hpct7, hmt7, hx5_7, hrt7⟩ := step_mul_ex (regions := regions) (fetch_ps hsl (k := 3) (by decide) rfl (by omega) hpct6) hpct6 (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hx6_8, hrt8⟩ := step_mul_ex (regions := regions) (fetch_ps hsl (k := 4) (by decide) rfl (by omega) hpct7) hpct7 (by decide)
  have hcs_lt : prev.2.2 + logs idx < 2 ^ 53 := by have := hsum_bound idx (by omega); have := hlog_bound idx hidx; rw [hcur_eq]; omega
  have hbs_lt : prev.2.1 < 2 ^ 53 := by have := hsum_bound prev.1 (by omega); rw [hbest_eq]; omega
  have hp1_lt : (prev.2.2 + logs idx) * prev.1 < 2 ^ 64 := by
    have := Nat.mul_le_mul (show prev.2.2 + logs idx ≤ 2 ^ 53 - 1 by omega) (show prev.1 ≤ 2048 by omega); omega
  have hp2_lt : prev.2.1 * (idx + 1) < 2 ^ 64 := by
    have := Nat.mul_le_mul (show prev.2.1 ≤ 2 ^ 53 - 1 by omega) (show idx + 1 ≤ 2048 by omega); omega
  have hx5_prod : (t8.getReg .x5).toNat = (prev.2.2 + logs idx) * prev.1 := by
    rw [hrt8 .x5 (by decide), hx5_7, hrt6 .x15, hcur_new, hrt6 .x16, ht5_16]
    rw [BitVec.toNat_mul, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hp1_lt]
  have hx6_prod : (t8.getReg .x6).toNat = prev.2.1 * (idx + 1) := by
    rw [hx6_8, hrt7 .x17 (by decide), hrt6 .x17, ht5_17, hrt7 .x14 (by decide), hrt6 .x14, ht5_14]
    rw [BitVec.toNat_mul, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hp2_lt]
  have r_mid := (rt6.thenDo rt7).thenDo rt8
  have hmt8' : t8.mem = s0.mem := hmt8.trans (hmt7.trans (hmt6.trans hmt5))
  have ht8_11 : t8.getReg .x11 = BitVec.ofNat 64 L_D := (hrt8 .x11 (by decide)).trans ((hrt7 .x11 (by decide)).trans ((hrt6 .x11).trans ht5_11))
  have ht8_12 : t8.getReg .x12 = BitVec.ofNat 64 (D_ptr + 8 * (idx * L_D)) := (hrt8 .x12 (by decide)).trans ((hrt7 .x12 (by decide)).trans ((hrt6 .x12).trans ht5_12))
  have ht8_13 : t8.getReg .x13 = BitVec.ofNat 64 t := (hrt8 .x13 (by decide)).trans ((hrt7 .x13 (by decide)).trans ((hrt6 .x13).trans ht5_13))
  have ht8_14 : t8.getReg .x14 = BitVec.ofNat 64 (idx + 1) := (hrt8 .x14 (by decide)).trans ((hrt7 .x14 (by decide)).trans ((hrt6 .x14).trans ht5_14))
  have ht8_15 : t8.getReg .x15 = BitVec.ofNat 64 (prev.2.2 + logs idx) := (hrt8 .x15 (by decide)).trans ((hrt7 .x15 (by decide)).trans ((hrt6 .x15).trans hcur_new))
  have ht8_16 : t8.getReg .x16 = BitVec.ofNat 64 prev.1 := (hrt8 .x16 (by decide)).trans ((hrt7 .x16 (by decide)).trans ((hrt6 .x16).trans ht5_16))
  have ht8_17 : t8.getReg .x17 = BitVec.ofNat 64 prev.2.1 := (hrt8 .x17 (by decide)).trans ((hrt7 .x17 (by decide)).trans ((hrt6 .x17).trans ht5_17))
  have ht8_cs : ∀ r, IsCalleeSaved r → t8.getReg r = s0.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrt8 r hne.2).trans ((hrt7 r hne.1).trans ((hrt6 r).trans (ht5_cs r hr)))
  obtain ⟨idx', rfl⟩ : ∃ idx', idx = idx' + 1 := ⟨idx - 1, by omega⟩
  have hloop_step : prefixSelectLoop logs (idx' + 2) =
      if (prev.2.2 + logs (idx' + 1)) * prev.1 < prev.2.1 * (idx' + 2)
      then (idx' + 2, prev.2.2 + logs (idx' + 1), prev.2.2 + logs (idx' + 1))
      else (prev.1, prev.2.1, prev.2.2 + logs (idx' + 1)) := rfl
  by_cases hcmp : (prev.2.2 + logs (idx' + 1)) * prev.1 < prev.2.1 * (idx' + 2)
  · obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ := step_bgeu_nt_ex (regions := regions) (fetch_ps hsl (k := 5) (by decide) rfl (by omega) hpct8) hpct8 (by rw [hx5_prod, hx6_prod]; exact hcmp)
    obtain ⟨t10, rt10, hpct10, hmt10, hx16_10, hrt10⟩ := step_mv_ex (regions := regions) (fetch_ps hsl (k := 6) (by decide) rfl (by omega) hpct9) hpct9 (by decide)
    obtain ⟨t11, rt11, hpct11, hmt11, hx17_11, hrt11⟩ := step_mv_ex (regions := regions) (fetch_ps hsl (k := 7) (by decide) rfl (by omega) hpct10) hpct10 (by decide)
    obtain ⟨sf, rtail, hpcf, hmf, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hfcs⟩ :=
      prefixSelect_tail_step hslice ht hLD hidx hpct11 (hmt11.trans (hmt10.trans (hmt9.trans hmt8')))
        ((hrt11 .x11 (by decide)).trans ((hrt10 .x11 (by decide)).trans ((hrt9 .x11).trans ht8_11)))
        ((hrt11 .x12 (by decide)).trans ((hrt10 .x12 (by decide)).trans ((hrt9 .x12).trans ht8_12)))
        ((hrt11 .x13 (by decide)).trans ((hrt10 .x13 (by decide)).trans ((hrt9 .x13).trans ht8_13)))
        ((hrt11 .x14 (by decide)).trans ((hrt10 .x14 (by decide)).trans ((hrt9 .x14).trans ht8_14)))
        ((hrt11 .x15 (by decide)).trans ((hrt10 .x15 (by decide)).trans ((hrt9 .x15).trans ht8_15)))
        ((hrt11 .x16 (by decide)).trans (hx16_10.trans ((hrt9 .x14).trans ht8_14)))
        (hx17_11.trans ((hrt10 .x15 (by decide)).trans ((hrt9 .x15).trans ht8_15)))
        (fun r hr => by
          have hne : r ≠ .x16 ∧ r ≠ .x17 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hrt11 r hne.2).trans ((hrt10 r hne.1).trans ((hrt9 r).trans (ht8_cs r hr))))
    have hnxt : prefixSelectLoop logs (idx' + 2) = (idx' + 2, prev.2.2 + logs (idx' + 1), prev.2.2 + logs (idx' + 1)) := by
      rw [hloop_step, ite_eq_left hcmp]
    rw [hnxt]; exact ⟨sf, (GuardedRunsLe.of_exact ((((r_mid.thenDo rt9).thenDo rt10).thenDo rt11).thenDo rtail)).mono (by omega) (by omega), hpcf, hmf, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hfcs⟩
  · obtain ⟨t9, rt9, hpct9, hmt9, hrt9⟩ := step_bgeu_taken_ex (regions := regions) (fetch_ps hsl (k := 5) (by decide) rfl (by omega) hpct8) hpct8 (by rw [hx5_prod, hx6_prod]; exact Nat.le_of_not_lt hcmp) (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨sf, rtail, hpcf, hmf, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hfcs⟩ :=
      prefixSelect_tail_step hslice ht hLD hidx hpct9 (hmt9.trans hmt8')
        ((hrt9 .x11).trans ht8_11) ((hrt9 .x12).trans ht8_12) ((hrt9 .x13).trans ht8_13) ((hrt9 .x14).trans ht8_14)
        ((hrt9 .x15).trans ht8_15) ((hrt9 .x16).trans ht8_16) ((hrt9 .x17).trans ht8_17) (fun r hr => (hrt9 r).trans (ht8_cs r hr))
    have hnxt : prefixSelectLoop logs (idx' + 2) = (prev.1, prev.2.1, prev.2.2 + logs (idx' + 1)) := by
      rw [hloop_step, ite_eq_right hcmp]
    rw [hnxt]; exact ⟨sf, (GuardedRunsLe.of_exact ((r_mid.thenDo rt9).thenDo rtail)).mono (by omega) (by omega), hpcf, hmf, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hfcs⟩

/-- Loop-body lemma for `prefixSelectCode` (one iteration `j = idx + 1`). -/
private theorem prefixSelect_body_step {regions : MemoryRegions} {image : Image}
    {base D_ptr t L_D idx : Nat} {s0 st : State}
    (hslice : SliceAt image base prefixSelectCode) (hD : BufOk regions image D_ptr (t * L_D) false)
    (ht : t ≤ 2048) (hLD_pos : 0 < L_D) (hLD : L_D ≤ 2048)
    (hpos : ∀ i, i < t → 0 < getU s0 (D_ptr + 8 * (i * L_D)) L_D) (hidx : idx < t)
    (hpc : st.pc = pcAt (base + 7)) (hmem : st.mem = s0.mem)
    (hx11 : st.getReg .x11 = BitVec.ofNat 64 L_D) (hx12 : st.getReg .x12 = BitVec.ofNat 64 (D_ptr + 8 * (idx * L_D)))
    (hx13 : st.getReg .x13 = BitVec.ofNat 64 t) (hx14 : st.getReg .x14 = BitVec.ofNat 64 (idx + 1))
    (hx15 : st.getReg .x15 = BitVec.ofNat 64 (if idx = 0 then 0 else (prefixSelectLoop (fun i => intLog2BinSq (getU s0 (D_ptr + 8 * (i * L_D)) L_D) 24) idx).2.2))
    (hx16 : st.getReg .x16 = BitVec.ofNat 64 (if idx = 0 then 1 else (prefixSelectLoop (fun i => intLog2BinSq (getU s0 (D_ptr + 8 * (i * L_D)) L_D) 24) idx).1))
    (hx17 : st.getReg .x17 = BitVec.ofNat 64 (if idx = 0 then 0 else (prefixSelectLoop (fun i => intLog2BinSq (getU s0 (D_ptr + 8 * (i * L_D)) L_D) 24) idx).2.1))
    (hcs : ∀ r, IsCalleeSaved r → st.getReg r = s0.getReg r) :
    let logs := fun i => intLog2BinSq (getU s0 (D_ptr + 8 * (i * L_D)) L_D) 24
    let nxt := prefixSelectLoop logs (idx + 1)
    ∃ st' : State, GuardedRunsLe regions image st st' (555 + 6 * L_D) (605 + 6 * L_D) ∧
      st'.pc = pcAt (base + 7) ∧ st'.mem = s0.mem ∧
      st'.getReg .x11 = BitVec.ofNat 64 L_D ∧ st'.getReg .x12 = BitVec.ofNat 64 (D_ptr + 8 * ((idx + 1) * L_D)) ∧
      st'.getReg .x13 = BitVec.ofNat 64 t ∧ st'.getReg .x14 = BitVec.ofNat 64 (idx + 2) ∧
      st'.getReg .x15 = BitVec.ofNat 64 nxt.2.2 ∧ st'.getReg .x16 = BitVec.ofNat 64 nxt.1 ∧
      st'.getReg .x17 = BitVec.ofNat 64 nxt.2.1 ∧ (∀ r, IsCalleeSaved r → st'.getReg r = s0.getReg r) := by
  dsimp only; set logs := fun i => intLog2BinSq (getU s0 (D_ptr + 8 * (i * L_D)) L_D) 24
  have hsl_pre := sl_ps_pre hslice; have hsl_post := sl_ps_post hslice
  have hge_t : (st.getReg .x14).toNat ≤ (st.getReg .x13).toNat := by rw [hx14, hx13, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_bltu_nt_ex (regions := regions) (fetch_ps hsl_pre (k := 7) (by decide) rfl (by omega) hpc) hpc hge_t
  obtain ⟨t2, rt2, hpct2, hmt2, hx10_2, hrt2⟩ := step_mv_ex (regions := regions) (fetch_ps hsl_pre (k := 8) (by decide) rfl (by omega) hpct1) hpct1 (by decide)
  have hsl_log : SliceAt image (base + 9) intLog2BinSqCore := sl_ps_log hslice
  have hbuf_i : BufOk regions image (D_ptr + 8 * (idx * L_D)) L_D false := hD.sub (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L_D hidx)
  have hget_i : getU t2 (D_ptr + 8 * (idx * L_D)) L_D = getU s0 (D_ptr + 8 * (idx * L_D)) L_D :=
    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmt2, hmt1, hmem]
  have hval_i : 0 < getU t2 (D_ptr + 8 * (idx * L_D)) L_D := by rw [hget_i]; exact hpos idx hidx
  obtain ⟨t3, rt3, hpct3, hmt3, hreg3, hx10_3⟩ :=
    intLog2BinSqCore_spec hsl_log hbuf_i hLD_pos (by omega) hval_i hpct2
      (hx10_2.trans ((hrt1 .x12).trans hx12)) ((hrt2 .x11 (by decide)).trans ((hrt1 .x11).trans hx11))
  have hx10_log : t3.getReg .x10 = BitVec.ofNat 64 (logs idx) := by rw [hx10_3, hget_i]
  have hpct3' : t3.pc = pcAt (base + 57) := by rw [hpct3, show base + 9 + 48 = base + 57 by omega]
  have hmt3' : t3.mem = s0.mem := hmt3.trans (hmt2.trans (hmt1.trans hmem))
  have ht3_keep : ∀ r, Log2Preserved r → t3.getReg r = st.getReg r := fun r hr => (hreg3 r hr).trans ((hrt2 r hr.2).trans (hrt1 r))
  obtain ⟨t4, rt4, hpct4, hmt4, hx15_4, hrt4⟩ := step_add_ex (regions := regions) (fetch_ps hsl_post (k := 0) (by decide) rfl (by omega) hpct3') hpct3' (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx5_5, hrt5⟩ := step_li12_ex (regions := regions) (fetch_ps hsl_post (k := 1) (by decide) rfl (by omega) hpct4) hpct4 (by decide)
  rw [sext12_one] at hx5_5
  have r_pre := ((GuardedRunsLe.of_exact (rt1.thenDo rt2)).thenDo rt3).thenDo (GuardedRunsLe.of_exact (rt4.thenDo rt5))
  have ht5_11 : t5.getReg .x11 = BitVec.ofNat 64 L_D := (hrt5 .x11 (by decide)).trans ((hrt4 .x11 (by decide)).trans ((ht3_keep .x11 (by decide)).trans hx11))
  have ht5_12 : t5.getReg .x12 = BitVec.ofNat 64 (D_ptr + 8 * (idx * L_D)) := (hrt5 .x12 (by decide)).trans ((hrt4 .x12 (by decide)).trans ((ht3_keep .x12 (by decide)).trans hx12))
  have ht5_13 : t5.getReg .x13 = BitVec.ofNat 64 t := (hrt5 .x13 (by decide)).trans ((hrt4 .x13 (by decide)).trans ((ht3_keep .x13 (by decide)).trans hx13))
  have ht5_14 : t5.getReg .x14 = BitVec.ofNat 64 (idx + 1) := (hrt5 .x14 (by decide)).trans ((hrt4 .x14 (by decide)).trans ((ht3_keep .x14 (by decide)).trans hx14))
  have ht5_cs : ∀ r, IsCalleeSaved r → t5.getReg r = s0.getReg r := fun r hr => by
    have hne : Log2Preserved r ∧ r ≠ .x15 ∧ r ≠ .x5 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrt5 r hne.2.2).trans ((hrt4 r hne.2.1).trans ((ht3_keep r hne.1).trans (hcs r hr)))
  by_cases hidx0 : idx = 0
  · subst hidx0
    have hcur1 : t5.getReg .x15 = BitVec.ofNat 64 (logs 0) := by
      rw [hrt5 .x15 (by decide), hx15_4, ht3_keep .x15 (by decide), hx15, hx10_log]; simp only [↓reduceIte, bv64_add, Nat.zero_add]
    have heq1 : t5.getReg .x14 = t5.getReg .x5 := by rw [ht5_14, hx5_5]
    obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_beq_taken_ex (regions := regions) (fetch_ps hsl_post (k := 2) (by decide) rfl (by omega) hpct5) hpct5 heq1 (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨t7, rt7, hpct7, hmt7, hx16_7, hrt7⟩ := step_mv_ex (regions := regions) (fetch_ps hsl_post (k := 6) (by decide) rfl (by omega) hpct6) hpct6 (by decide)
    obtain ⟨t8, rt8, hpct8, hmt8, hx17_8, hrt8⟩ := step_mv_ex (regions := regions) (fetch_ps hsl_post (k := 7) (by decide) rfl (by omega) hpct7) hpct7 (by decide)
    obtain ⟨sf, rtail, hpcf, hmf, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hfcs⟩ :=
      prefixSelect_tail_step hslice ht hLD hidx hpct8 (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans hmt3')))))
        ((hrt8 .x11 (by decide)).trans ((hrt7 .x11 (by decide)).trans ((hrt6 .x11).trans ht5_11)))
        ((hrt8 .x12 (by decide)).trans ((hrt7 .x12 (by decide)).trans ((hrt6 .x12).trans ht5_12)))
        ((hrt8 .x13 (by decide)).trans ((hrt7 .x13 (by decide)).trans ((hrt6 .x13).trans ht5_13)))
        ((hrt8 .x14 (by decide)).trans ((hrt7 .x14 (by decide)).trans ((hrt6 .x14).trans ht5_14)))
        ((hrt8 .x15 (by decide)).trans ((hrt7 .x15 (by decide)).trans ((hrt6 .x15).trans hcur1)))
        ((hrt8 .x16 (by decide)).trans (hx16_7.trans ((hrt6 .x14).trans ht5_14)))
        (hx17_8.trans ((hrt7 .x15 (by decide)).trans ((hrt6 .x15).trans hcur1)))
        (fun r hr => by
          have hne : r ≠ .x16 ∧ r ≠ .x17 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hrt8 r hne.2).trans ((hrt7 r hne.1).trans ((hrt6 r).trans (ht5_cs r hr))))
    exact ⟨sf, ((r_pre.thenDo (GuardedRunsLe.of_exact ((rt6.thenDo rt7).thenDo rt8))).thenDo (GuardedRunsLe.of_exact rtail)).mono (by omega) (by omega),
      hpcf, hmf, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hfcs⟩
  · have hcur_new : t5.getReg .x15 = BitVec.ofNat 64 ((prefixSelectLoop logs idx).2.2 + logs idx) := by
      rw [hrt5 .x15 (by decide), hx15_4, ht3_keep .x15 (by decide), hx15, hx10_log]; simp only [hidx0, ↓reduceIte, bv64_add]
    have ht5_16 : t5.getReg .x16 = BitVec.ofNat 64 (prefixSelectLoop logs idx).1 := by
      rw [hrt5 .x16 (by decide), hrt4 .x16 (by decide), ht3_keep .x16 (by decide), hx16]; simp only [hidx0, ↓reduceIte]
    have ht5_17 : t5.getReg .x17 = BitVec.ofNat 64 (prefixSelectLoop logs idx).2.1 := by
      rw [hrt5 .x17 (by decide), hrt4 .x17 (by decide), ht3_keep .x17 (by decide), hx17]; simp only [hidx0, ↓reduceIte]
    have hlog_bound : ∀ i, i < t → logs i < 2 ^ 42 := fun i hi => by
      have hlt := intLog2BinSq_lt (fb := 24) (hpos i hi)
      have hnl : Nat.log 2 (getU s0 (D_ptr + 8 * (i * L_D)) L_D) < 64 * L_D :=
        Nat.log_lt_of_lt_pow (by have := hpos i hi; omega) (getU_lt s0 _ L_D)
      have h2 : (Nat.log 2 (getU s0 (D_ptr + 8 * (i * L_D)) L_D) + 1) * 2 ^ 24 ≤ (64 * 2048) * 2 ^ 24 :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [logs]; omega
    obtain ⟨sf, rcmp, hpcf, hmf, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hfcs⟩ :=
      prefixSelect_cmp_step hslice ht hLD hlog_bound (by omega) hidx hpct5 (hmt5.trans (hmt4.trans hmt3'))
        hx5_5 ht5_11 ht5_12 ht5_13 ht5_14 hcur_new ht5_16 ht5_17 ht5_cs
    exact ⟨sf, (r_pre.thenDo rcmp).mono (by omega) (by omega), hpcf, hmf, hf11, hf12, hf13, hf14, hf15, hf16, hf17, hfcs⟩

/-- **Master Relocatable Spec for `prefixSelectCode` (71 instrs, ZERO memory writes):**
Selects `k = prefixSelectRef logs t ∈ [1, t]` minimizing average 24-bit fixed-point `log2(D[i])`
via exact 64-bit unsigned cross-multiplication. -/
theorem prefixSelect_spec {regions : MemoryRegions} {image : Image}
    {base D_ptr t L_D ret : Nat} {s : State}
    (hslice : SliceAt image base prefixSelectCode) (hD : BufOk regions image D_ptr (t * L_D) false)
    (ht_pos : 1 ≤ t) (ht : t ≤ 2048) (hLD_pos : 0 < L_D) (hLD : L_D ≤ 2048)
    (hpos : ∀ i, i < t → 0 < getU s (D_ptr + 8 * (i * L_D)) L_D)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D_ptr) (hx11 : s.getReg .x11 = BitVec.ofNat 64 t)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L_D) :
    let logs := fun i => intLog2BinSq (getU s (D_ptr + 8 * (i * L_D)) L_D) 24
    let k := prefixSelectRef logs t
    ∃ s' : State, GuardedRunsLe regions image s s' (10 + t * (555 + 6 * L_D)) (10 + t * (605 + 6 * L_D)) ∧
      s'.pc = pcAt ret ∧ s'.mem = s.mem ∧ (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = BitVec.ofNat 64 k ∧ 1 ≤ k ∧ k ≤ t ∧
      ∀ j, 1 ≤ j → j ≤ t → prefixLogSum logs k * j ≤ prefixLogSum logs j * k := by
  dsimp only; set logs := fun i => intLog2BinSq (getU s (D_ptr + 8 * (i * L_D)) L_D) 24
  have hsl_pre := sl_ps_pre hslice; have hsl_post := sl_ps_post hslice
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨p1, rp1, hpcp1, hmp1, hx13_1, hrp1⟩ := step_mv_ex (regions := regions) (fetch_ps hsl_pre (k := 0) (by decide) rfl (by omega) hpc0) hpc0 (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx11_2, hrp2⟩ := step_mv_ex (regions := regions) (fetch_ps hsl_pre (k := 1) (by decide) rfl (by omega) hpcp1) hpcp1 (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx12_3, hrp3⟩ := step_mv_ex (regions := regions) (fetch_ps hsl_pre (k := 2) (by decide) rfl (by omega) hpcp2) hpcp2 (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx14_4, hrp4⟩ := step_li12_ex (regions := regions) (fetch_ps hsl_pre (k := 3) (by decide) rfl (by omega) hpcp3) hpcp3 (by decide)
  obtain ⟨p5, rp5, hpcp5, hmp5, hx15_5, hrp5⟩ := step_li12_ex (regions := regions) (fetch_ps hsl_pre (k := 4) (by decide) rfl (by omega) hpcp4) hpcp4 (by decide)
  obtain ⟨p6, rp6, hpcp6, hmp6, hx16_6, hrp6⟩ := step_li12_ex (regions := regions) (fetch_ps hsl_pre (k := 5) (by decide) rfl (by omega) hpcp5) hpcp5 (by decide)
  obtain ⟨p7, rp7, hpcp7, hmp7, hx17_7, hrp7⟩ := step_li12_ex (regions := regions) (fetch_ps hsl_pre (k := 6) (by decide) rfl (by omega) hpcp6) hpcp6 (by decide)
  rw [sext12_one] at hx14_4 hx16_6; rw [sext12_zero] at hx15_5 hx17_7
  have r_pro := (((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7
  have hm_p7 : p7.mem = s.mem := hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))))
  let Inv : Nat → State → Prop := fun idx st =>
    st.pc = pcAt (base + 7) ∧ st.mem = s.mem ∧ st.getReg .x11 = BitVec.ofNat 64 L_D ∧
    st.getReg .x12 = BitVec.ofNat 64 (D_ptr + 8 * (idx * L_D)) ∧ st.getReg .x13 = BitVec.ofNat 64 t ∧
    st.getReg .x14 = BitVec.ofNat 64 (idx + 1) ∧
    st.getReg .x15 = BitVec.ofNat 64 (if idx = 0 then 0 else (prefixSelectLoop logs idx).2.2) ∧
    st.getReg .x16 = BitVec.ofNat 64 (if idx = 0 then 1 else (prefixSelectLoop logs idx).1) ∧
    st.getReg .x17 = BitVec.ofNat 64 (if idx = 0 then 0 else (prefixSelectLoop logs idx).2.1) ∧
    (∀ r, IsCalleeSaved r → st.getReg r = s.getReg r)
  have h0 : Inv 0 p7 := ⟨hpcp7, hm_p7,
    (hrp7 .x11 (by decide)).trans ((hrp6 .x11 (by decide)).trans ((hrp5 .x11 (by decide)).trans ((hrp4 .x11 (by decide)).trans ((hrp3 .x11 (by decide)).trans (hx11_2.trans ((hrp1 .x12 (by decide)).trans hx12)))))),
    by rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
       exact (hrp7 .x12 (by decide)).trans ((hrp6 .x12 (by decide)).trans ((hrp5 .x12 (by decide)).trans ((hrp4 .x12 (by decide)).trans (hx12_3.trans ((hrp2 .x10 (by decide)).trans ((hrp1 .x10 (by decide)).trans hx10)))))),
    (hrp7 .x13 (by decide)).trans ((hrp6 .x13 (by decide)).trans ((hrp5 .x13 (by decide)).trans ((hrp4 .x13 (by decide)).trans ((hrp3 .x13 (by decide)).trans ((hrp2 .x13 (by decide)).trans (hx13_1.trans hx11)))))),
    (hrp7 .x14 (by decide)).trans ((hrp6 .x14 (by decide)).trans ((hrp5 .x14 (by decide)).trans hx14_4)),
    (hrp7 .x15 (by decide)).trans ((hrp6 .x15 (by decide)).trans hx15_5), (hrp7 .x16 (by decide)).trans hx16_6, hx17_7,
    fun r hr => by
      have hne : r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrp7 r hne.2.2.2.2.2.2).trans ((hrp6 r hne.2.2.2.2.2.1).trans ((hrp5 r hne.2.2.2.2.1).trans
        ((hrp4 r hne.2.2.2.1).trans ((hrp3 r hne.2.1).trans ((hrp2 r hne.1).trans (hrp1 r hne.2.2.1))))))⟩
  have hstep : ∀ idx st, idx < t → Inv idx st →
      ∃ st', GuardedRunsLe regions image st st' (555 + 6 * L_D) (605 + 6 * L_D) ∧ st'.mem = st.mem ∧ Inv (idx + 1) st' := by
    intro idx st hidx ⟨hpc_i, hm_i, h11, h12, h13, h14, h15, h16, h17, hcs_i⟩
    obtain ⟨st', r', hpc', hm', h11', h12', h13', h14', h15', h16', h17', hcs'⟩ :=
      prefixSelect_body_step hslice hD ht hLD_pos hLD hpos hidx hpc_i hm_i h11 h12 h13 h14 h15 h16 h17 hcs_i
    exact ⟨st', r', hm'.trans hm_i.symm, hpc', hm', h11', h12', h13', h14',
      by simp only [Nat.succ_ne_zero, ↓reduceIte]; exact h15',
      by simp only [Nat.succ_ne_zero, ↓reduceIte]; exact h16',
      by simp only [Nat.succ_ne_zero, ↓reduceIte]; exact h17', hcs'⟩
  obtain ⟨s3, rloop, _, hpc3, hm3, _, _, hx13_3, hx14_3, _, hx16_3, _, hcs3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => b.mem = a.mem) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1) t hstep h0
  have hlt_exit : (s3.getReg .x13).toNat < (s3.getReg .x14).toNat := by rw [hx13_3, hx14_3, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ := step_bltu_taken_ex (regions := regions) (fetch_ps hsl_pre (k := 7) (by decide) rfl (by omega) hpc3) hpc3 hlt_exit (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e2, re2, hpce2, hme2, hx10_e2, hre2⟩ := step_mv_ex (regions := regions) (fetch_ps hsl_post (k := 12) (by decide) rfl (by omega) hpce1) hpce1 (by decide)
  obtain ⟨sf, rsf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (fetch_ps hsl_post (k := 13) (by decide) rfl (by omega) hpce2) hpce2 ((hre2 .x1 (by decide)).trans ((hre1 .x1).trans ((hcs3 .x1 (by decide)).trans hra))) hret
  obtain ⟨hk1, hkt, _, _, hmin⟩ := prefixSelectLoop_inv logs t ht_pos
  have hx10_f : sf.getReg .x10 = BitVec.ofNat 64 (prefixSelectRef logs t) := by
    rw [hrf .x10, hx10_e2, hre1 .x16, hx16_3]; simp only [show t ≠ 0 by omega, ↓reduceIte]; rfl
  exact ⟨sf, (((GuardedRunsLe.of_exact r_pro).thenDo rloop).thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo rsf))).mono (by omega) (by omega),
    hpcf, hmf.trans (hme2.trans (hme1.trans hm3)),
    fun r hr => by
      have hne : r ≠ .x10 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrf r).trans ((hre2 r hne).trans ((hre1 r).trans (hcs3 r hr))),
    hx10_f, hk1, hkt, hmin⟩

-- =====================================================================
-- Section 3: Exact `prefixGeoMean` Near-Optimality Transfer
-- =====================================================================

/-- **Exact `prefixGeoMean` Optimality Bound from Fixed-Point `prefixSelect`:**
If `D[i] > 0` approximates `2^P * r_i^2` within relative error `ε_D ∈ [0, 1)`, and `k`
minimizes average 24-bit fixed-point `log2`, then for EVERY `1 ≤ j ≤ t`:
`prefixGeoMean r k ≤ 2^((2^(-24) + 2^(-60))/2) * √((1 + ε_D) / (1 - ε_D)) * prefixGeoMean r j`. -/
theorem prefixSelect_geoMean_bound {t k : ℕ} (r : Fin t → ℝ) (D : ℕ → ℕ)
    (hr : ∀ i : Fin t, 0 < r i) (hD_pos : ∀ i, i < t → 0 < D i)
    {P : ℕ} {ε_D : ℝ} (hε0 : 0 ≤ ε_D) (hε1 : ε_D < 1)
    (hD_lo : ∀ i : Fin t, (1 - ε_D) * (r i) ^ 2 ≤ (D i.val : ℝ) / (2 : ℝ) ^ P)
    (hD_hi : ∀ i : Fin t, (D i.val : ℝ) / (2 : ℝ) ^ P ≤ (1 + ε_D) * (r i) ^ 2)
    (hk1 : 1 ≤ k) (hkt : k ≤ t)
    (hmin : ∀ j, 1 ≤ j → j ≤ t →
      prefixLogSum (fun i => intLog2BinSq (D i) 24) k * j ≤ prefixLogSum (fun i => intLog2BinSq (D i) 24) j * k)
    (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    prefixGeoMean r k ≤
      (2 : ℝ) ^ (((1 : ℝ) / (2 : ℝ) ^ 24 + 1 / (2 : ℝ) ^ 60) / 2) *
        Real.sqrt ((1 + ε_D) / (1 - ε_D)) * prefixGeoMean r j := by
  set δ : ℝ := 1 / (2 : ℝ) ^ 24 + 1 / (2 : ℝ) ^ 60; set logs := fun i => intLog2BinSq (D i) 24
  have h1m : 0 < 1 - ε_D := by linarith
  have h1p : 0 < 1 + ε_D := by linarith
  have hgk_pos : 0 < prefixGeoMean r k := prefixGeoMean_pos r hr hkt
  have hgj_pos : 0 < prefixGeoMean r j := prefixGeoMean_pos r hr hjt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hlog_prod : ∀ (m : ℕ) (_hm0 : 0 < m) (hmt : m ≤ t),
      Real.logb 2 (prefixGeoMean r m) = (∑ i ∈ Finset.range m, Real.logb 2 (natExt r i)) / (m : ℝ) := by
    intro m _ hmt
    unfold prefixGeoMean rootDet
    rw [Real.logb_rpow_eq_mul_logb_of_pos (prefixProd_pos r hr hmt), inv_mul_eq_div]
    congr 1; unfold prefixProd
    have hne : ∀ i ∈ Finset.range m, natExt r i ≠ 0 := fun i hi => by
      have hit : i < t := lt_of_lt_of_le (Finset.mem_range.mp hi) hmt
      simp only [natExt, dite_eq_left hit]; exact (hr ⟨i, hit⟩).ne'
    rw [Real.logb, Real.log_prod hne, Finset.sum_div]; rfl
  have hcoord : ∀ i, i < t →
      Real.logb 2 (1 - ε_D) + 2 * Real.logb 2 (natExt r i) ≤ Real.logb 2 (D i : ℝ) - (P : ℝ) ∧
      Real.logb 2 (D i : ℝ) - (P : ℝ) ≤ Real.logb 2 (1 + ε_D) + 2 * Real.logb 2 (natExt r i) := fun i hi => by
    have hri_pos : 0 < natExt r i := by simp only [natExt, dite_eq_left hi]; exact hr ⟨i, hi⟩
    have hDi_pos : (0 : ℝ) < (D i : ℝ) := by exact_mod_cast hD_pos i hi
    have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := pow_pos (by norm_num) P
    have hdiv_eq : Real.logb 2 ((D i : ℝ) / (2 : ℝ) ^ P) = Real.logb 2 (D i : ℝ) - (P : ℝ) := by
      rw [Real.logb_div hDi_pos.ne' h2P_pos.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hlo' : (1 - ε_D) * (natExt r i) ^ 2 ≤ (D i : ℝ) / (2 : ℝ) ^ P := by simpa only [natExt, dite_eq_left hi] using hD_lo ⟨i, hi⟩
    have hhi' : (D i : ℝ) / (2 : ℝ) ^ P ≤ (1 + ε_D) * (natExt r i) ^ 2 := by simpa only [natExt, dite_eq_left hi] using hD_hi ⟨i, hi⟩
    rw [← hdiv_eq]; constructor
    · have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos h1m (sq_pos_of_pos hri_pos)) hlo'
      rw [Real.logb_mul h1m.ne' (sq_pos_of_pos hri_pos).ne', Real.logb_pow] at h; simpa only [Nat.cast_ofNat] using h
    · have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hDi_pos h2P_pos) hhi'
      rw [Real.logb_mul h1p.ne' (sq_pos_of_pos hri_pos).ne', Real.logb_pow] at h; simpa only [Nat.cast_ofNat] using h
  have hsum_k : (k : ℝ) * Real.logb 2 (1 - ε_D) + 2 * (∑ i ∈ Finset.range k, Real.logb 2 (natExt r i)) ≤
      ((prefixLogSum logs k : ℝ) / (2 : ℝ) ^ 24 + (k : ℝ) * δ) - (k : ℝ) * (P : ℝ) := by
    have h1 : ∑ i ∈ Finset.range k, (Real.logb 2 (1 - ε_D) + 2 * Real.logb 2 (natExt r i)) ≤
        ∑ i ∈ Finset.range k, (((logs i : ℝ) / (2 : ℝ) ^ 24 + δ) - (P : ℝ)) :=
      Finset.sum_le_sum fun i hi => by
        have hit : i < t := lt_of_lt_of_le (Finset.mem_range.mp hi) hkt
        linarith [(hcoord i hit).1, (intLog2BinSq_err (hD_pos i hit)).2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div] at h1
    have hpl : (∑ i ∈ Finset.range k, (logs i : ℝ)) = (prefixLogSum logs k : ℝ) := by unfold prefixLogSum; push_cast; rfl
    rw [hpl] at h1; linarith
  have hsum_j : ((prefixLogSum logs j : ℝ) / (2 : ℝ) ^ 24) - (j : ℝ) * (P : ℝ) ≤
      (j : ℝ) * Real.logb 2 (1 + ε_D) + 2 * (∑ i ∈ Finset.range j, Real.logb 2 (natExt r i)) := by
    have h1 : ∑ i ∈ Finset.range j, (((logs i : ℝ) / (2 : ℝ) ^ 24) - (P : ℝ)) ≤
        ∑ i ∈ Finset.range j, (Real.logb 2 (1 + ε_D) + 2 * Real.logb 2 (natExt r i)) :=
      Finset.sum_le_sum fun i hi => by
        have hit : i < t := lt_of_lt_of_le (Finset.mem_range.mp hi) hjt
        linarith [(hcoord i hit).2, (intLog2BinSq_err (hD_pos i hit)).1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div] at h1
    have hpl : (∑ i ∈ Finset.range j, (logs i : ℝ)) = (prefixLogSum logs j : ℝ) := by unfold prefixLogSum; push_cast; rfl
    rw [hpl] at h1; linarith
  have havg : (prefixLogSum logs k : ℝ) / (2 : ℝ) ^ 24 / (k : ℝ) ≤ (prefixLogSum logs j : ℝ) / (2 : ℝ) ^ 24 / (j : ℝ) := by
    have hm : (prefixLogSum logs k : ℝ) * (j : ℝ) ≤ (prefixLogSum logs j : ℝ) * (k : ℝ) := by exact_mod_cast hmin j hj1 hjt
    have hP24 : (0 : ℝ) < (2 : ℝ) ^ 24 := pow_pos (by norm_num) 24
    rw [div_div, div_div, div_le_div_iff₀ (mul_pos hP24 hk_pos) (mul_pos hP24 hj_pos)]; nlinarith
  have hdiv_k : Real.logb 2 (1 - ε_D) + 2 * Real.logb 2 (prefixGeoMean r k) ≤
      (prefixLogSum logs k : ℝ) / (2 : ℝ) ^ 24 / (k : ℝ) + δ - (P : ℝ) := by
    rw [hlog_prod k (by omega) hkt]
    have h1 := div_le_div_of_nonneg_right hsum_k hk_pos.le
    have hrew1 : ((k : ℝ) * Real.logb 2 (1 - ε_D) + 2 * ∑ i ∈ Finset.range k, Real.logb 2 (natExt r i)) / (k : ℝ) =
        Real.logb 2 (1 - ε_D) + 2 * ((∑ i ∈ Finset.range k, Real.logb 2 (natExt r i)) / (k : ℝ)) := by field_simp [hk_pos.ne']
    have hrew2 : (((prefixLogSum logs k : ℝ) / (2 : ℝ) ^ 24 + (k : ℝ) * δ) - (k : ℝ) * (P : ℝ)) / (k : ℝ) =
        (prefixLogSum logs k : ℝ) / (2 : ℝ) ^ 24 / (k : ℝ) + δ - (P : ℝ) := by field_simp [hk_pos.ne']
    linarith
  have hdiv_j : (prefixLogSum logs j : ℝ) / (2 : ℝ) ^ 24 / (j : ℝ) - (P : ℝ) ≤
      Real.logb 2 (1 + ε_D) + 2 * Real.logb 2 (prefixGeoMean r j) := by
    rw [hlog_prod j (by omega) hjt]
    have h1 := div_le_div_of_nonneg_right hsum_j hj_pos.le
    have hrew1 : (((prefixLogSum logs j : ℝ) / (2 : ℝ) ^ 24) - (j : ℝ) * (P : ℝ)) / (j : ℝ) =
        (prefixLogSum logs j : ℝ) / (2 : ℝ) ^ 24 / (j : ℝ) - (P : ℝ) := by field_simp [hj_pos.ne']
    have hrew2 : ((j : ℝ) * Real.logb 2 (1 + ε_D) + 2 * ∑ i ∈ Finset.range j, Real.logb 2 (natExt r i)) / (j : ℝ) =
        Real.logb 2 (1 + ε_D) + 2 * ((∑ i ∈ Finset.range j, Real.logb 2 (natExt r i)) / (j : ℝ)) := by field_simp [hj_pos.ne']
    linarith
  have hlog_ineq : Real.logb 2 (prefixGeoMean r k) ≤
      δ / 2 + (Real.logb 2 (1 + ε_D) - Real.logb 2 (1 - ε_D)) / 2 + Real.logb 2 (prefixGeoMean r j) := by linarith
  have hrhs_pos : 0 < (2 : ℝ) ^ (δ / 2) * Real.sqrt ((1 + ε_D) / (1 - ε_D)) * prefixGeoMean r j := by positivity
  have hlog_rhs : Real.logb 2 ((2 : ℝ) ^ (δ / 2) * Real.sqrt ((1 + ε_D) / (1 - ε_D)) * prefixGeoMean r j) =
      δ / 2 + (Real.logb 2 (1 + ε_D) - Real.logb 2 (1 - ε_D)) / 2 + Real.logb 2 (prefixGeoMean r j) := by
    have hsq_pos : 0 < Real.sqrt ((1 + ε_D) / (1 - ε_D)) := Real.sqrt_pos.mpr (div_pos h1p h1m)
    rw [Real.logb_mul (mul_pos (by positivity) hsq_pos).ne' hgj_pos.ne', Real.logb_mul (by positivity) hsq_pos.ne',
        Real.logb_rpow (by norm_num) (by norm_num), Real.sqrt_eq_rpow,
        Real.logb_rpow_eq_mul_logb_of_pos (div_pos h1p h1m), Real.logb_div h1p.ne' h1m.ne']; ring
  rw [← hlog_rhs] at hlog_ineq
  have h2pow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_ineq
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hgk_pos, Real.rpow_logb (by norm_num) (by norm_num) hrhs_pos] at h2pow

end Compressor.Primal
