import Submission.BigIntMul
import Submission.Code

section Submission_Labels
namespace HermiteSVP.Gen

def lbl_entry : Nat := 0
def lbl_bi_zero : Nat := 91
def lbl_biz_l : Nat := 92
def lbl_biz_d : Nat := 98
def lbl_bi_copy : Nat := 99
def lbl_bic_l : Nat := 100
def lbl_bic_d : Nat := 108
def lbl_bi_set_i64 : Nat := 109
def lbl_bisi_l : Nat := 112
def lbl_bisi_d : Nat := 118
def lbl_bi_neg : Nat := 119
def lbl_bin_l : Nat := 121
def lbl_bin_d : Nat := 132
def lbl_bi_add : Nat := 133
def lbl_bia_l : Nat := 135
def lbl_bia_d : Nat := 150
def lbl_bi_sub : Nat := 151
def lbl_bis_l : Nat := 153
def lbl_bis_d : Nat := 168
def lbl_bi_is_zero : Nat := 169
def lbl_biiz_l : Nat := 170
def lbl_biiz_y : Nat := 177
def lbl_biiz_n : Nat := 179
def lbl_bi_cmp_s : Nat := 181
def lbl_bics_lp : Nat := 191
def lbl_bics_l : Nat := 201
def lbl_bics_g : Nat := 203
def lbl_bics_e : Nat := 205
def lbl_bi_cmp_u : Nat := 207
def lbl_bicu_lp : Nat := 208
def lbl_bicu_l : Nat := 218
def lbl_bicu_g : Nat := 220
def lbl_bicu_e : Nat := 222
def lbl_bi_mul_u : Nat := 224
def lbl_mu_i : Nat := 236
def lbl_mu_j : Nat := 242
def lbl_mu_jd : Nat := 261
def lbl_mu_d : Nat := 267
def lbl_bi_mul_s : Nat := 269
def lbl_ms_na : Nat := 292
def lbl_ms_b : Nat := 298
def lbl_ms_nb : Nat := 313
def lbl_ms_m : Nat := 319
def lbl_ms_d : Nat := 335
def lbl_bi_div_u : Nat := 337
def lbl_du_l : Nat := 353
def lbl_du_sh : Nat := 366
def lbl_du_shd : Nat := 377
def lbl_du_ge : Nat := 388
def lbl_du_sb : Nat := 394
def lbl_du_sbd : Nat := 409
def lbl_du_next : Nat := 424
def lbl_du_d : Nat := 426
def lbl_bi_sdiv_pos : Nat := 428
def lbl_sdp_na : Nat := 448
def lbl_sdp_d : Nat := 454
def lbl_sdp_out : Nat := 473
def lbl_bi_cdiv_pos : Nat := 475
def lbl_cd_inc : Nat := 500
def lbl_cd_d : Nat := 509
def lbl_bi_fdiv_pos : Nat := 511
def lbl_fd_dec : Nat := 530
def lbl_fd_d : Nat := 540
def lbl_bi_round_div : Nat := 542
def lbl_rd_sx : Nat := 562
def lbl_rd_sxd : Nat := 568
def lbl_rd_p2 : Nat := 608
def lbl_rd_p2d : Nat := 620
def lbl_rd_inc : Nat := 630
def lbl_rd_il : Nat := 634
def lbl_rd_neg : Nat := 643
def lbl_rd_n2 : Nat := 660
def lbl_rd_n2d : Nat := 672
def lbl_rd_dec : Nat := 682
def lbl_rd_dl : Nat := 686
def lbl_rd_d : Nat := 696
def lbl_bi_isqrt : Nat := 698
def lbl_isq_l : Nat := 706
def lbl_isq_next : Nat := 751
def lbl_isq_d : Nat := 755
def lbl_bi_mul_small : Nat := 757
def lbl_bims_l : Nat := 759
def lbl_bims_d : Nat := 772
def lbl_bi_sext : Nat := 773
def lbl_bisx_cp : Nat := 775
def lbl_bisx_sign : Nat := 784
def lbl_bisx_pad : Nat := 785
def lbl_bisx_d : Nat := 791
def lbl_fp_gram_dot : Nat := 792
def lbl_fg_lp : Nat := 806
def lbl_fg_done : Nat := 841
def lbl_fp_chol_row : Nat := 850
def lbl_fc_j : Nat := 853
def lbl_fc_l : Nat := 878
def lbl_fc_mu_row : Nat := 897
def lbl_fc_mul : Nat := 904
def lbl_fc_ldone : Nat := 930
def lbl_fc_jnext : Nat := 961
def lbl_fc_done : Nat := 965
def lbl_fplll_run : Nat := 967
def lbl_fl_lp : Nat := 983
def lbl_fl_ldtmp : Nat := 990
def lbl_fl_ldtmp_d : Nat := 1008
def lbl_fl_sr : Nat := 1011
def lbl_fl_qok : Nat := 1039
def lbl_fl_updb : Nat := 1055
def lbl_fl_updb_d : Nat := 1096
def lbl_fl_updm : Nat := 1098
def lbl_fl_srn : Nat := 1138
def lbl_fl_srdone : Nat := 1142
def lbl_fl_sttmp : Nat := 1144
def lbl_fl_sttmp_d : Nat := 1162
def lbl_fl_sw : Nat := 1259
def lbl_fl_swd : Nat := 1268
def lbl_fl_sw1 : Nat := 1274
def lbl_fl_pass : Nat := 1288
def lbl_fl_cmu : Nat := 1290
def lbl_fl_cmud : Nat := 1309
def lbl_fl_done : Nat := 1319
def lbl_fp_enum_block : Nat := 1321
def lbl_en_init_bx : Nat := 1357
def lbl_en_init_rem0 : Nat := 1366
def lbl_en_fresh : Nat := 1425
def lbl_en_sj_lp : Nat := 1436
def lbl_en_sj_neg : Nat := 1490
def lbl_en_sj_next : Nat := 1510
def lbl_en_sj_done : Nat := 1515
def lbl_en_try : Nat := 1647
def lbl_en_leaf : Nat := 1773
def lbl_en_next : Nat := 1803
def lbl_en_up : Nat := 1812
def lbl_en_done : Nat := 1819
def lbl_db_row_swap : Nat := 1822
def lbl_dbrs_lp : Nat := 1827
def lbl_dbrs_done : Nat := 1835
def lbl_db_row_addmul : Nat := 1836
def lbl_dbra_lp : Nat := 1841
def lbl_dbra_neg : Nat := 1879
def lbl_dbra_next : Nat := 1901
def lbl_dbra_done : Nat := 1905
def lbl_fp_euclid_primal : Nat := 1907
def lbl_ep_cp : Nat := 1924
def lbl_ep_r_init : Nat := 1932
def lbl_ep_r_lp : Nat := 1934
def lbl_ep_w_lp : Nat := 1946
def lbl_ep_abs1 : Nat := 1967
def lbl_ep_abs2 : Nat := 1970
def lbl_ep_q_pos : Nat := 1975
def lbl_ep_swap : Nat := 1983
def lbl_ep_r_next : Nat := 1990
def lbl_ep_done : Nat := 2004
def lbl_fp_dual_setup : Nat := 2016
def lbl_ds_i_lp : Nat := 2030
def lbl_ds_j_lp : Nat := 2045
def lbl_ds_t_lp : Nat := 2087
def lbl_ds_store : Nat := 2182
def lbl_ds_i_next : Nat := 2232
def lbl_ds_d_init : Nat := 2246
def lbl_ds_d_lp : Nat := 2257
def lbl_ds_done : Nat := 2345
def lbl_fp_euclid_dual : Nat := 2357
def lbl_ed_cp : Nat := 2374
def lbl_ed_rnd_lp : Nat := 2385
def lbl_ed_scan : Nat := 2401
def lbl_ed_sabs : Nat := 2409
def lbl_ed_set_min : Nat := 2411
def lbl_ed_cnt_only : Nat := 2413
def lbl_ed_scan_next : Nat := 2414
def lbl_ed_scan_done : Nat := 2416
def lbl_ed_red_init : Nat := 2425
def lbl_ed_red_lp : Nat := 2427
def lbl_ed_abs1 : Nat := 2453
def lbl_ed_abs2 : Nat := 2456
def lbl_ed_q_pos : Nat := 2462
def lbl_ed_red_next : Nat := 2470
def lbl_ed_done : Nat := 2484
def lbl_fpdbkz_main : Nat := 2496
def lbl_db_in_i : Nat := 2588
def lbl_db_in_c : Nat := 2591
def lbl_db_in_inext : Nat := 2614
def lbl_db_in_done : Nat := 2618
def lbl_db_tours_init : Nat := 2630
def lbl_db_tour_lp : Nat := 2648
def lbl_db_fwd_lp : Nat := 2661
def lbl_db_bwd_init : Nat := 2706
def lbl_db_bwd_lp : Nat := 2717
def lbl_db_tour_next : Nat := 2796
def lbl_db_final_primal : Nat := 2810
def lbl_db_out_row0 : Nat := 2816
def lbl_db_out_lp : Nat := 2817
def lbl_db_halt : Nat := 2834

def FP_N : Nat := 1024
def FP_MAX_Q : Nat := 16
def DBKZ_K : Nat := 16
def DBKZ_L_EXP : Nat := 5
def FP_P_WORDS : Nat := 39
def FP_P : Nat := 2496
def FP_L_B : Nat := 9
def FP_L_BTMP : Nat := 31
def FP_L_MU : Nat := 40
def FP_L_W : Nat := 86
def FP_L_CHOL : Nat := 63
def FP_L_UPDM : Nat := 43
def FP_L_UPB : Nat := 22
def FP_DELTA_NUM : Nat := 128
def FP_DELTA_DEN : Nat := 131

end HermiteSVP.Gen
end Submission_Labels

section Submission_RiscvAsm

/-! Reusable RV64IM single-step, existential hiding, and `BigInt` memory helpers
for the universal `L`-limb exact Bareiss delta-LLL + integer SVP solver. -/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Read 64-bit word at byte address `a`. -/
abbrev rdW (s : State) (a : Nat) : BitVec 64 := s.getMem (BitVec.ofNat 64 a)

/-- Unsigned value of `L` little-endian 64-bit limbs at byte address `ptr`. -/
def getU (s : State) (ptr L : Nat) : Nat :=
  ∑ i ∈ Finset.range L, (rdW s (ptr + 8 * i)).toNat * 2 ^ (64 * i)

/-- Signed two's-complement value of `L` little-endian 64-bit limbs at byte address `ptr`. -/
def getS (s : State) (ptr L : Nat) : Int :=
  let u := getU s ptr L
  if u < 2 ^ (64 * L - 1) then (u : Int) else (u : Int) - (2 ^ (64 * L) : Nat)

theorem getU_zero (s : State) (ptr : Nat) : getU s ptr 0 = 0 := by simp [getU]

theorem getU_succ (s : State) (ptr L : Nat) :
    getU s ptr (L + 1) = getU s ptr L + (rdW s (ptr + 8 * L)).toNat * 2 ^ (64 * L) := by
  simp [getU, Finset.sum_range_succ]

theorem getU_lt (s : State) (ptr L : Nat) : getU s ptr L < 2 ^ (64 * L) := by
  induction L with
  | zero => simp [getU]
  | succ L ih =>
    rw [getU_succ]
    have hw : (rdW s (ptr + 8 * L)).toNat < 2 ^ 64 := (rdW s (ptr + 8 * L)).isLt
    have hmul : (rdW s (ptr + 8 * L)).toNat * 2 ^ (64 * L) ≤ (2 ^ 64 - 1) * 2 ^ (64 * L) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpow : 2 ^ (64 * (L + 1)) = 2 ^ 64 * 2 ^ (64 * L) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    omega

theorem getU_congr {s s' : State} {ptr L : Nat}
    (h : ∀ i, i < L → rdW s' (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    getU s' ptr L = getU s ptr L := by
  unfold getU
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem getS_congr {s s' : State} {ptr L : Nat}
    (h : ∀ i, i < L → rdW s' (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    getS s' ptr L = getS s ptr L := by
  unfold getS; rw [getU_congr h]

theorem getU_eq_zero_iff (s : State) (ptr L : Nat) :
    getU s ptr L = 0 ↔ ∀ i, i < L → rdW s (ptr + 8 * i) = 0#64 := by
  induction L with
  | zero => simp [getU]
  | succ L ih =>
    rw [getU_succ]
    constructor
    · intro h i hi
      have h1 : getU s ptr L = 0 := by omega
      have h2 : (rdW s (ptr + 8 * L)).toNat * 2 ^ (64 * L) = 0 := by omega
      by_cases he : i = L
      · subst he
        have hp : 2 ^ (64 * i) ≠ 0 := by positivity
        have hz : (rdW s (ptr + 8 * i)).toNat = 0 := (mul_eq_zero.mp h2).resolve_right hp
        exact BitVec.eq_of_toNat_eq hz
      · exact (ih.mp h1) i (by omega)
    · intro h
      have h1 := ih.mpr fun i hi => h i (by omega)
      have h2 : rdW s (ptr + 8 * L) = 0#64 := h L (by omega)
      simp [h1, h2]

theorem mem_setReg (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

theorem getReg_x0 (s : State) : s.getReg .x0 = 0#64 := rfl

theorem access_word8 {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (BitVec.ofNat 64 address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (BitVec.ofNat 64 address).toNat = address :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

/-- Non-memory ordinary RV64IM instruction step (`ADD`, `SUB`, `MUL`, `MULHU`, branches, jumps, etc.). -/
theorem step_pure {regions : MemoryRegions} {s : State} {idx : Nat} {instr : Instr}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base instr))
    (hnomem : memAccess s instr = none)
    (hnotbad : ¬∃ c r, instr = .CSRS c r)
    (hnotctrl : instr ≠ .ECALL ∧ instr ≠ .EBREAK)
    (hnotpseudo : (∀ rd imm, instr ≠ .LI rd imm) ∧ (∀ rd rs, instr ≠ .MV rd rs) ∧ instr ≠ .NOP) :
    GuardedRuns regions image s (execInstrBr s instr) 1 (instructionCycles (.base instr)) := by
  apply GuardedRuns.ordinary (fetch_of_code image s idx (.base instr) hidx hpc hdec)
  · simp [instructionMemoryAllowed, hnomem]
  · cases instr <;> simp_all [ordinaryStep, memoryArgumentsValid, memAccess]

/-- Doubleword load (`LD rd, off(rs1)`). -/
theorem step_ld {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {off : BitVec 12} {addr : Nat}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.LD rd rs1 off)))
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0)
    (hperm : regions.permits image addr 8 false = true) :
    GuardedRuns regions image s (execInstrBr s (.LD rd rs1 off)) 1 1 := by
  have h64 : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  apply GuardedRuns.ordinary (fetch_of_code image s idx (.base (.LD rd rs1 off)) hidx hpc hdec)
  · change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 false = true
    rw [haddr, hnat]; exact hperm
  · change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
    rw [haddr, access_word8 hmem halign]; rfl

/-- Doubleword store (`SD rs1, rs2, off`). -/
theorem step_sd {regions : MemoryRegions} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 12} {addr : Nat}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SD rs1 rs2 off)))
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0)
    (hperm : regions.permits image addr 8 true = true) :
    GuardedRuns regions image s (execInstrBr s (.SD rs1 rs2 off)) 1 1 := by
  have h64 : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  apply GuardedRuns.ordinary (fetch_of_code image s idx (.base (.SD rs1 rs2 off)) hidx hpc hdec)
  · change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 true = true
    rw [haddr, hnat]; exact hperm
  · change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
    rw [haddr, access_word8 hmem halign]; rfl

/-- Weakening a `GuardedRuns` cycle count bound to upper bounds on steps and cycles. -/
def GuardedRunsLe (regions : MemoryRegions) (start finish : State)
    (stepBound cycleBound : Nat) : Prop :=
  ∃ steps cycles, steps ≤ stepBound ∧ cycles ≤ cycleBound ∧
    GuardedRuns regions image start finish steps cycles

theorem GuardedRunsLe.of_exact {regions : MemoryRegions} {start finish : State}
    {steps cycles : Nat} (h : GuardedRuns regions image start finish steps cycles) :
    GuardedRunsLe regions start finish steps cycles :=
  ⟨steps, cycles, le_rfl, le_rfl, h⟩

theorem GuardedRunsLe.zero {regions : MemoryRegions} (s : State) :
    GuardedRunsLe regions s s 0 0 :=
  GuardedRunsLe.of_exact (GuardedRuns.zero regions image s)

theorem GuardedRunsLe.thenDo {regions : MemoryRegions} {s0 s1 s2 : State}
    {st1 cy1 st2 cy2 : Nat}
    (h1 : GuardedRunsLe regions s0 s1 st1 cy1)
    (h2 : GuardedRunsLe regions s1 s2 st2 cy2) :
    GuardedRunsLe regions s0 s2 (st1 + st2) (cy1 + cy2) := by
  obtain ⟨a1, c1, ha1, hc1, r1⟩ := h1
  obtain ⟨a2, c2, ha2, hc2, r2⟩ := h2
  exact ⟨a1 + a2, c1 + c2, by omega, by omega, r1.thenDo r2⟩

theorem GuardedRunsLe.mono {regions : MemoryRegions} {s0 s1 : State}
    {st1 cy1 st2 cy2 : Nat}
    (h : GuardedRunsLe regions s0 s1 st1 cy1) (hst : st1 ≤ st2) (hcy : cy1 ≤ cy2) :
    GuardedRunsLe regions s0 s1 st2 cy2 := by
  obtain ⟨a, c, ha, hc, r⟩ := h
  exact ⟨a, c, ha.trans hst, hc.trans hcy, r⟩

theorem GuardedRunsLe.halt_success {regions : MemoryRegions} {s0 sf : State}
    {st cy W : Nat} (h : GuardedRunsLe regions s0 sf st cy) (hst : st + 1 ≤ W) (hcy : cy + 1 ≤ W)
    (hfetch : fetch image sf = some (.base .ECALL))
    (hx5 : sf.getReg .x5 = 1#64) (hx10 : sf.getReg .x10 = 0#64) :
    let res := execute image W s0 (some regions)
    res.exit = .success ∧ res.state = sf ∧ res.cycles ≤ W := by
  obtain ⟨a, c, ha, hc, r⟩ := h
  have hW_eq : W = a + ((W - a - 1) + 1) := by omega
  have hrun := r.halt_success hfetch hx5 hx10 (W - a - 1)
  rw [← hW_eq] at hrun
  dsimp only
  rw [hrun]
  exact ⟨rfl, rfl, by dsimp; omega⟩

/-- Memory read after `SD` at a different aligned 8-byte address. -/
theorem rdW_exec_sd_ne {s : State} {rs1 rs2 : Reg} {off : BitVec 12} {addr a : Nat}
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (haddr_lt : addr < 2 ^ 64) (ha_lt : a < 2 ^ 64) (hne : a ≠ addr) :
    rdW (execInstrBr s (.SD rs1 rs2 off)) a = rdW s a := by
  have hbv_ne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 addr := fun he => by
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt haddr_lt] at this
    exact hne this
  dsimp only [execInstrBr, rdW, MachineState.getMem, MachineState.setPC, MachineState.setMem]
  rw [haddr]
  simp [hbv_ne]

/-- Memory read after `SD` at the written aligned 8-byte address. -/
theorem rdW_exec_sd_eq {s : State} {rs1 rs2 : Reg} {off : BitVec 12} {addr : Nat}
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr) :
    rdW (execInstrBr s (.SD rs1 rs2 off)) addr = s.getReg rs2 := by
  dsimp only [execInstrBr, rdW, MachineState.getMem, MachineState.setPC, MachineState.setMem]
  rw [haddr]; simp

end HermiteSVP.Gen
end Submission_RiscvAsm
