import Submission.Compressor.Adapters.BareissCellCore

/-!
# Relocatable RV64IM `CellLayout64 → Cholesky` Converter: `MU_out` Loop, Master Spec & Bridges

Completes `Compressor.Adapters.BareissCellCore` with the nested mirrored `MU_out` loop,
epilogue, master `IsFullCalleeSaved` `JALR`-returning specification `cellLayout64ToCholesky_spec`,
and exact half-ULP error theorem `cellLayout64ToCholesky_err_le`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal

private theorem cb_slot1d_end_le {q k L : Nat} (hq : q < k) :
    q * L + L ≤ k * L := by
  have h := Nat.mul_le_mul_right L hq
  rwa [Nat.succ_mul] at h

private theorem cb_slot2d_end_le {r col k L : Nat} (hr : r < k) (hcol : col < k) :
    (r * k + col) * L + L ≤ k * k * L := by
  have h1 : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k hr
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 := Nat.mul_le_mul_right L (show r * k + col + 1 ≤ k * k by omega)
  rwa [Nat.add_mul, Nat.one_mul] at h2

private theorem cb_slot2d_lt_pow61 {r col k L : Nat} (hr : r < k) (hcol : col < k)
    (hk : k < 2 ^ 20) (hL : L < 2 ^ 20) : (r * k + col) * L < 2 ^ 61 := by
  have h1 : r * k + col < k * k := by
    have h := Nat.mul_le_mul_right k hr; rw [Nat.succ_mul] at h; omega
  have h2 : k * k < 2 ^ 20 * 2 ^ 20 := Nat.mul_lt_mul'' hk hk
  have h3 : (r * k + col) * L < 2 ^ 40 * 2 ^ 20 := Nat.mul_lt_mul'' (by omega) hL
  omega

private theorem cb_ret_lt {base k : Nat} (hb : 0x1000 + 4 * (base + 411) < 2 ^ 64)
    (hk : k ≤ 411) : 0x1000 + 4 * (base + k) < 2 ^ 64 := by omega

private theorem cb_getU_eq_of_rdW_eq {s1 s2 : State} {p1 p2 L : Nat}
    (h : ∀ l < L, rdW s1 (p1 + 8 * l) = rdW s2 (p2 + 8 * l)) :
    getU s1 p1 L = getU s2 p2 L := by
  induction L with
  | zero => simp only [getU_zero]
  | succ k ih =>
    rw [getU_succ, getU_succ, ih (fun l hl => h l (by omega)), h k (by omega)]

private theorem cb_getS_eq_of_rdW_eq {s1 s2 : State} {p1 p2 L : Nat}
    (h : ∀ l < L, rdW s1 (p1 + 8 * l) = rdW s2 (p2 + 8 * l)) :
    getS s1 p1 L = getS s2 p2 L := by
  unfold getS; rw [cb_getU_eq_of_rdW_eq h]

/-- Part 3a (`64..87`): unpack `nu[a+i, a+j]` into `tmpNum` and `det[a+j+1]` into `tmpDen`. -/
private theorem cb_mu_unpack_pair {regions image base c s0 st i j}
    (ctx : CBCtx regions image base c s0) (hi : i < c.k) (hj : j < i)
    (hpc : st.pc = pcAt (base + 64))
    (hx26 : st.getReg .x26 = BitVec.ofNat 64 i) (hx27 : st.getReg .x27 = BitVec.ofNat 64 j)
    (hinv : CBInv c s0 st) :
    ∃ st' : State,
      GuardedRunsLe regions image st st' (26 + 2 * digit32UnpackCyc c.L_in) (26 + 2 * digit32UnpackCyc c.L_in) ∧
      st'.pc = pcAt (base + 87) ∧
      st'.getReg .x26 = BitVec.ofNat 64 i ∧ st'.getReg .x27 = BitVec.ofNat 64 j ∧
      MemOnlyIn st st' c.tmpNumPtr (c.tmpNumPtr + 16 * c.L_in) ∧
      CBInv c s0 st' ∧
      getS st' c.tmpNumPtr c.L_in = cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)) ∧
      getS st' c.tmpDenPtr c.L_in = cellIntVal s0 (c.detPtr (c.a + j + 1)) := by
  have hsl := cbSlice_p2 ctx.hsl
  have hd_eq := hinv.desc_eq ctx
  have hk_lt : c.k < 2 ^ 64 := by have := ctx.hok.hak; have := ctx.hok.hk_bnd; omega
  have hlt_j : (st.getReg .x27).toNat < (st.getReg .x26).toNat := by
    rw [hx27, hx26, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hpc) hpc hlt_j
  obtain ⟨a2, ra2, hpa2, hma2, hx5_2, hra2⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx6_3, hra3⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx5_4, hra4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx5_5, hra5⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hpa4) hpa4 (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx6_6, hra6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hpa5) hpa5 ctx.hok.hdesc (i := 10) (by decide) (by rw [hra5 .x8 (by decide), hra4 .x8 (by decide), hra3 .x8 (by decide), hra2 .x8 (by decide), hra1 .x8, hinv.hs0]; exact bv64_add_sext12_nat (off := 80) (by decide)) (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx5_7, hra7⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hpa6) hpa6 (by decide)
  obtain ⟨a8, ra8, hpa8, hma8, hx7_8, hra8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hpa7) hpa7 ctx.hok.hdesc (i := 9) (by decide) (by rw [hra7 .x8 (by decide), hra6 .x8 (by decide), hra5 .x8 (by decide), hra4 .x8 (by decide), hra3 .x8 (by decide), hra2 .x8 (by decide), hra1 .x8, hinv.hs0]; exact bv64_add_sext12_nat (off := 72) (by decide)) (by decide)
  obtain ⟨a9, ra9, hpa9, hma9, hx11_9, hra9⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hpa8) hpa8 (by decide)
  obtain ⟨a10, ra10, hpa10, hma10, hx10_10, hra10⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hpa9) hpa9 (by decide) (by rw [hra9 .x9 (by decide), hra8 .x9 (by decide), hra7 .x9 (by decide), hra6 .x9 (by decide), hra5 .x9 (by decide), hra4 .x9 (by decide), hra3 .x9 (by decide), hra2 .x9 (by decide), hra1 .x9, hinv.hs1]) (by decide)
  obtain ⟨a11, ra11, hpa11, hma11, hx12_11, hra11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hpa10) hpa10 (by decide)
  obtain ⟨a12, ra12, hpa12, hma12, hx1_12, hra12⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hpa11) hpa11 (cb_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm_a12 : a12.mem = st.mem := hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))))))
  have ha12_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → a12.getReg r = st.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hra12 r h1).trans ((hra11 r hn.2.2.2.2.2).trans ((hra10 r hn.2.2.2.1).trans ((hra9 r hn.2.2.2.2.1).trans
      ((hra8 r hn.2.2.1).trans ((hra7 r hn.1).trans ((hra6 r hn.2.1).trans ((hra5 r hn.1).trans ((hra4 r hn.1).trans
        ((hra3 r hn.2.1).trans ((hra2 r hn.1).trans (hra1 r)))))))))))
  have ha12_11 : a12.getReg .x11 = BitVec.ofNat 64 (c.nuPtr (c.a + i) (c.a + j)) := by
    rw [hra12 .x11 (by decide), hra11 .x11 (by decide), hra10 .x11 (by decide), hx11_9, hx7_8,
        show rdW a7 (c.desc_ptr + 8 * 9) = rdW st (c.desc_ptr + 8 * 9) by unfold rdW MachineState.getMem; rw [hma7, hma6, hma5, hma4, hma3, hma2, hma1],
        hd_eq.2.2.2.2.2.2.2.2.2.1, hra8 .x5 (by decide), hx5_7, hra6 .x5 (by decide), hx5_5, hx5_4,
        hra3 .x5 (by decide), hx5_2, hra1 .x19, hinv.hs3, hra1 .x26, hx26,
        hra3 .x18 (by decide), hra2 .x18 (by decide), hra1 .x18, hinv.hs2,
        hra4 .x6 (by decide), hx6_3, hra2 .x19 (by decide), hra1 .x19, hinv.hs3,
        hra2 .x27 (by decide), hra1 .x27, hx27, hx6_6,
        show rdW a5 (c.desc_ptr + 8 * 10) = rdW st (c.desc_ptr + 8 * 10) by unfold rdW MachineState.getMem; rw [hma5, hma4, hma3, hma2, hma1],
        hd_eq.2.2.2.2.2.2.2.2.2.2.1, bv64_add, bv64_add, bv64_mul_nat, bv64_add, bv64_mul_nat, bv64_add]; rfl
  have hinv_a12 : CBInv c s0 a12 := hinv.preserve (fun r hr h1 _ _ => ha12_cs r hr h1)
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm_a12]) (MemExcept.of_mem_eq hm_a12 _)
  have hnv1 := hinv_a12.nu_valid_eq ctx hj hi
  have hdisj_un1 : c.tmpNumPtr + 8 * c.L_in ≤ c.nuPtr (c.a + i) (c.a + j) - 16 ∨
      c.nuPtr (c.a + i) (c.a + j) + 8 * c.nu_cap ≤ c.tmpNumPtr := by
    have hd := ctx.hok.hnu_disj_S i j hj hi
    dsimp only [CellBareissCfg.tmpNumPtr, cellBareissScratchWords, divWorkWords] at hd ⊢
    rcases hd with h | h <;> omega
  obtain ⟨u1, ru1, hpu1, hnt1, _, hmu1, hval1⟩ := digit32Unpack_spec_pcAt (cbSlice_unpack ctx.hsl)
    ctx.buf_tmpNum (ctx.hok.hnu_buf i j hj hi) hnv1.1 hdisj_un1
    ctx.hok.hLin_pos (by have := ctx.hok.hL_bnd; omega)
    (by rw [hnv1.2.1]; exact ctx.hok.hnu_len i j hj hi)
    (by rw [hnv1.2.2]; exact ctx.hok.hnu_lo i j hj hi)
    (by rw [hnv1.2.2]; exact ctx.hok.hnu_hi i j hj hi)
    hpa12 (by rw [hx1_12])
    ((hra12 .x10 (by decide)).trans ((hra11 .x10 (by decide)).trans hx10_10))
    ha12_11
    ((hra12 .x12 (by decide)).trans (hx12_11.trans ((hra10 .x21 (by decide)).trans ((hra9 .x21 (by decide)).trans
      ((hra8 .x21 (by decide)).trans ((hra7 .x21 (by decide)).trans ((hra6 .x21 (by decide)).trans ((hra5 .x21 (by decide)).trans
        ((hra4 .x21 (by decide)).trans ((hra3 .x21 (by decide)).trans ((hra2 .x21 (by decide)).trans ((hra1 .x21).trans hinv.hs5))))))))))))
  have hinv_u1 : CBInv c s0 u1 := hinv_a12.preserve
    (fun r hr _ _ _ => hnt1 r (isNotTemp_of_isFullCalleeSaved (Or.inr hr)))
    (fun q hq => hmu1.rdW_eq (by have := ctx.hok.hscratch.lt_pow64; dsimp only [cellBareissScratchWords, divWorkWords] at *; omega) (by unfold CellBareissCfg.tmpNumPtr; omega))
    (MemExcept.of_memOnlyIn hmu1 fun _ h1 h2 => Or.inr (Or.inr
      ⟨by unfold CellBareissCfg.tmpNumPtr at h1; omega, by unfold CellBareissCfg.tmpNumPtr cellBareissScratchWords divWorkWords at *; omega⟩))
  have hu1_26 : u1.getReg .x26 = BitVec.ofNat 64 i := (hnt1 .x26 (by decide)).trans ((ha12_cs .x26 (by decide) (by decide)).trans hx26)
  have hu1_27 : u1.getReg .x27 = BitVec.ofNat 64 j := (hnt1 .x27 (by decide)).trans ((ha12_cs .x27 (by decide) (by decide)).trans hx27)
  have hd_u1 := hinv_u1.desc_eq ctx
  obtain ⟨b1, rb1, hpb1, hmb1, hx5_b1, hrb1⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hpu1) hpu1 (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx5_b2, hrb2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hpb1) hpb1 (by decide) (by rw [hx5_b1, hinv_u1.hs3, hu1_27, bv64_add]) (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx6_b3, hrb3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hpb2) hpb2 ctx.hok.hdesc (i := 8) (by decide) (by rw [hrb2 .x8 (by decide), hrb1 .x8 (by decide), hinv_u1.hs0]; exact bv64_add_sext12_nat (off := 64) (by decide)) (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx5_b4, hrb4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hpb3) hpb3 (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx7_b5, hrb5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hpb4) hpb4 ctx.hok.hdesc (i := 7) (by decide) (by rw [hrb4 .x8 (by decide), hrb3 .x8 (by decide), hrb2 .x8 (by decide), hrb1 .x8 (by decide), hinv_u1.hs0]; exact bv64_add_sext12_nat (off := 56) (by decide)) (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx11_b6, hrb6⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hpb5) hpb5 (by decide)
  obtain ⟨b7, rb7, hpb7, hmb7, hx5_b7, hrb7⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hpb6) hpb6 (by decide)
  obtain ⟨b8, rb8, hpb8, hmb8, hx6_b8, hrb8⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hpb7) hpb7 (by decide) (by rw [hrb7 .x9 (by decide), hrb6 .x9 (by decide), hrb5 .x9 (by decide), hrb4 .x9 (by decide), hrb3 .x9 (by decide), hrb2 .x9 (by decide), hrb1 .x9 (by decide), hinv_u1.hs1]) (by decide)
  obtain ⟨b9, rb9, hpb9, hmb9, hx10_b9, hrb9⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hpb8) hpb8 (by decide)
  obtain ⟨b10, rb10, hpb10, hmb10, hx12_b10, hrb10⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 24) (by decide) hpb9) hpb9 (by decide)
  obtain ⟨b11, rb11, hpb11, hmb11, hx1_b11, hrb11⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hpb10) hpb10 (cb_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm_b11 : b11.mem = u1.mem := hmb11.trans (hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))))))))
  have hb11_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → b11.getReg r = u1.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrb11 r h1).trans ((hrb10 r hn.2.2.2.2.2).trans ((hrb9 r hn.2.2.2.1).trans ((hrb8 r hn.2.1).trans
      ((hrb7 r hn.1).trans ((hrb6 r hn.2.2.2.2.1).trans ((hrb5 r hn.2.2.1).trans ((hrb4 r hn.1).trans
        ((hrb3 r hn.2.1).trans ((hrb2 r hn.1).trans (hrb1 r hn.1))))))))))
  have hb11_10 : b11.getReg .x10 = BitVec.ofNat 64 c.tmpDenPtr := by
    rw [hrb11 .x10 (by decide), hrb10 .x10 (by decide), hx10_b9, hx6_b8, hrb8 .x5 (by decide), hx5_b7,
        hrb6 .x21 (by decide), hrb5 .x21 (by decide), hrb4 .x21 (by decide), hrb3 .x21 (by decide),
        hrb2 .x21 (by decide), hrb1 .x21 (by decide), hinv_u1.hs5, slli3_eq_mul8' (by have := ctx.hok.hL_bnd; omega), bv64_add]; rfl
  have hb11_11 : b11.getReg .x11 = BitVec.ofNat 64 (c.detPtr (c.a + j + 1)) := by
    rw [hrb11 .x11 (by decide), hrb10 .x11 (by decide), hrb9 .x11 (by decide), hrb8 .x11 (by decide),
        hrb7 .x11 (by decide), hx11_b6, hx7_b5,
        show rdW b4 (c.desc_ptr + 8 * 7) = rdW u1 (c.desc_ptr + 8 * 7) by unfold rdW MachineState.getMem; rw [hmb4, hmb3, hmb2, hmb1],
        hd_u1.2.2.2.2.2.2.2.1, hrb5 .x5 (by decide), hx5_b4, hrb3 .x5 (by decide), hx5_b2, hx6_b3,
        show rdW b2 (c.desc_ptr + 8 * 8) = rdW u1 (c.desc_ptr + 8 * 8) by unfold rdW MachineState.getMem; rw [hmb2, hmb1],
        hd_u1.2.2.2.2.2.2.2.2.1, bv64_mul_nat, bv64_add]; rfl
  have hinv_b11 : CBInv c s0 b11 := hinv_u1.preserve (fun r hr h1 _ _ => hb11_cs r hr h1)
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm_b11]) (MemExcept.of_mem_eq hm_b11 _)
  have hdv2 : Digit32CellValid b11 (c.detPtr (c.a + j + 1)) c.det_cap ∧
      cellUsedLen b11 (c.detPtr (c.a + j + 1)) = cellUsedLen s0 (c.detPtr (c.a + j + 1)) ∧
      cellIntVal b11 (c.detPtr (c.a + j + 1)) = cellIntVal s0 (c.detPtr (c.a + j + 1)) := by
    simpa only [Nat.add_assoc] using hinv_b11.det_valid_eq ctx (r := j + 1) (by omega)
  have hdisj_un2 : c.tmpDenPtr + 8 * c.L_in ≤ c.detPtr (c.a + j + 1) - 16 ∨
      c.detPtr (c.a + j + 1) + 8 * c.det_cap ≤ c.tmpDenPtr := by
    have hd := ctx.hok.hdet_disj_S (j + 1) (by omega)
    rw [show c.a + (j + 1) = c.a + j + 1 by omega] at hd
    dsimp only [CellBareissCfg.tmpDenPtr, cellBareissScratchWords, divWorkWords] at *
    rcases hd with h | h <;> omega
  obtain ⟨u2, ru2, hpu2, hnt2, _, hmu2, hval2⟩ := digit32Unpack_spec_pcAt (cbSlice_unpack ctx.hsl)
    ctx.buf_tmpDen (by simpa only [Nat.add_assoc] using ctx.hok.hdet_buf (j + 1) (by omega))
    hdv2.1 hdisj_un2 ctx.hok.hLin_pos (by have := ctx.hok.hL_bnd; omega)
    (by rw [hdv2.2.1]; simpa only [Nat.add_assoc] using ctx.hok.hdet_len (j + 1) (by omega))
    (by rw [hdv2.2.2]; have := ctx.hok.hdet_pos (j + 1) (by omega); have hp : (0 : Int) ≤ 2 ^ (64 * c.L_in - 1) := Int.pow_nonneg (by decide); rw [show c.a + (j + 1) = c.a + j + 1 by omega] at this; omega)
    (by rw [hdv2.2.2]; simpa only [Nat.add_assoc] using ctx.hok.hdet_hi (j + 1) (by omega))
    hpb11 (by rw [hx1_b11]) hb11_10 hb11_11
    ((hrb11 .x12 (by decide)).trans (hx12_b10.trans ((hrb9 .x21 (by decide)).trans ((hrb8 .x21 (by decide)).trans
      ((hrb7 .x21 (by decide)).trans ((hrb6 .x21 (by decide)).trans ((hrb5 .x21 (by decide)).trans ((hrb4 .x21 (by decide)).trans
        ((hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans hinv_u1.hs5)))))))))))
  have hinv_u2 : CBInv c s0 u2 := hinv_b11.preserve
    (fun r hr _ _ _ => hnt2 r (isNotTemp_of_isFullCalleeSaved (Or.inr hr)))
    (fun q hq => hmu2.rdW_eq (by have := ctx.hok.hscratch.lt_pow64; dsimp only [cellBareissScratchWords, divWorkWords] at *; omega) (by unfold CellBareissCfg.tmpDenPtr; omega))
    (MemExcept.of_memOnlyIn hmu2 fun _ h1 h2 => Or.inr (Or.inr
      ⟨by unfold CellBareissCfg.tmpDenPtr at h1; omega, by unfold CellBareissCfg.tmpDenPtr cellBareissScratchWords divWorkWords at *; omega⟩))
  have hm_tot : MemOnlyIn st u2 c.tmpNumPtr (c.tmpNumPtr + 16 * c.L_in) :=
    ((MemOnlyIn.of_mem_eq hm_a12 _ _).trans (hmu1.mono le_rfl (by omega))).trans
      ((MemOnlyIn.of_mem_eq hm_b11 _ _).trans (hmu2.mono (by unfold CellBareissCfg.tmpNumPtr CellBareissCfg.tmpDenPtr; omega)
        (by unfold CellBareissCfg.tmpNumPtr CellBareissCfg.tmpDenPtr; omega)))
  have hval1_u2 : getS u2 c.tmpNumPtr c.L_in = cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)) := by
    have hcon := getS_congr (s := u1) (s' := u2) (ptr := c.tmpNumPtr) (L := c.L_in) fun q hq =>
      (hmu2.rdW_eq (by have := ctx.buf_tmpNum.lt_pow64; dsimp only [CellBareissCfg.tmpNumPtr] at *; omega)
        (by unfold CellBareissCfg.tmpNumPtr CellBareissCfg.tmpDenPtr; omega)).trans
        (by unfold rdW MachineState.getMem; rw [hm_b11])
    rw [hcon, hval1, hnv1.2.2]
  have r_a := ((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12
  have r_b := (((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10).thenDo rb11
  exact ⟨u2, (((GuardedRunsLe.of_exact r_a).thenDo ru1).thenDo (GuardedRunsLe.of_exact r_b)).thenDo ru2 |>.mono (by omega) (by omega),
    hpu2, (hnt2 .x26 (by decide)).trans ((hb11_cs .x26 (by decide) (by decide)).trans hu1_26),
    (hnt2 .x27 (by decide)).trans ((hb11_cs .x27 (by decide) (by decide)).trans hu1_27),
    hm_tot, hinv_u2, hval1_u2, hval2.trans hdv2.2.2⟩

/-- Part 3b (`87..101`): call `bareissDivRoundS` to compute signed `MU_out[i, j]`. -/
private theorem cb_mu_div_part {regions image base c s0 u2 i j}
    (ctx : CBCtx regions image base c s0) (hi : i < c.k) (hj : j < i)
    (hpc : u2.pc = pcAt (base + 87))
    (hx26 : u2.getReg .x26 = BitVec.ofNat 64 i) (hx27 : u2.getReg .x27 = BitVec.ofNat 64 j)
    (hinv : CBInv c s0 u2)
    (hnum_v : getS u2 c.tmpNumPtr c.L_in = cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)))
    (hden_v : getS u2 c.tmpDenPtr c.L_in = cellIntVal s0 (c.detPtr (c.a + j + 1))) :
    ∃ d1 : State,
      GuardedRunsLe regions image u2 d1 (16 + divRoundSCyc c.L_in c.P_words c.L_MU)
        (16 + divRoundSCyc c.L_in c.P_words c.L_MU) ∧
      d1.pc = pcAt (base + 101) ∧
      d1.getReg .x26 = BitVec.ofNat 64 i ∧ d1.getReg .x27 = BitVec.ofNat 64 j ∧
      MemExcept u2 d1 (fun a => InRange a (c.muOutPtr i j) (c.muOutPtr i j + 8 * c.L_MU) ∨
        InRange a c.divWorkPtr (c.divWorkPtr + 8 * divWorkWords c.L_in c.P_words)) ∧
      CBInv c s0 d1 ∧
      getS d1 (c.muOutPtr i j) c.L_MU =
        bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)))
          (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs := by
  have hsl := cbSlice_p2 ctx.hsl
  have hd_eq := hinv.desc_eq ctx
  obtain ⟨c1, rc1, hpc1, hmc1, hx5_1, hrc1⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hpc) hpc (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx5_2, hrc2⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx5_3, hrc3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 28) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx5_4, hrc4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 29) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨c5, rc5, hpc5, hmc5, hx6_5, hrc5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 30) (by decide) hpc4) hpc4 ctx.hok.hdesc (i := 12) (by decide) (by rw [hrc4 .x8 (by decide), hrc3 .x8 (by decide), hrc2 .x8 (by decide), hrc1 .x8 (by decide), hinv.hs0]; exact bv64_add_sext12_nat (off := 96) (by decide)) (by decide)
  obtain ⟨c6, rc6, hpc6, hmc6, hx10_6, hrc6⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 31) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨c7, rc7, hpc7, hmc7, hx11_7, hrc7⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 32) (by decide) hpc6) hpc6 (by decide) (by rw [hrc6 .x9 (by decide), hrc5 .x9 (by decide), hrc4 .x9 (by decide), hrc3 .x9 (by decide), hrc2 .x9 (by decide), hrc1 .x9 (by decide), hinv.hs1]) (by decide)
  obtain ⟨c8, rc8, hpc8, hmc8, hx5_8, hrc8⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 33) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨c9, rc9, hpc9, hmc9, hx12_9, hrc9⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 34) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨c10, rc10, hpc10, hmc10, hx13_10, hrc10⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 35) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨c11, rc11, hpc11, hmc11, hx14_11, hrc11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 36) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨c12, rc12, hpc12, hmc12, hx15_12, hrc12⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 37) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨c13, rc13, hpc13, hmc13, hx16_13, hrc13⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 38) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨c14, rc14, hpc14, hmc14, hx1_14, hrc14⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 39) (by decide) hpc13) hpc13 (cb_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm_c14 : c14.mem = u2.mem := hmc14.trans (hmc13.trans (hmc12.trans (hmc11.trans (hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))))))))
  have hc14_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → c14.getReg r = u2.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrc14 r h1).trans ((hrc13 r hn.2.2.2.2.2.2.2.2).trans ((hrc12 r hn.2.2.2.2.2.2.2.1).trans
      ((hrc11 r hn.2.2.2.2.2.2.1).trans ((hrc10 r hn.2.2.2.2.2.1).trans ((hrc9 r hn.2.2.2.2.1).trans
        ((hrc8 r hn.1).trans ((hrc7 r hn.2.2.2.1).trans ((hrc6 r hn.2.2.1).trans ((hrc5 r hn.2.1).trans
          ((hrc4 r hn.1).trans ((hrc3 r hn.1).trans ((hrc2 r hn.1).trans (hrc1 r hn.1)))))))))))))
  have hmul_lt : (i * c.k + j) * c.L_MU < 2 ^ 61 :=
    cb_slot2d_lt_pow61 hi (by omega) (by have := ctx.hok.hak; have := ctx.hok.hk_bnd; omega)
      (by have := ctx.hok.hL_bnd; omega)
  have hc14_10 : c14.getReg .x10 = BitVec.ofNat 64 (c.muOutPtr i j) := by
    rw [hrc14 .x10 (by decide), hrc13 .x10 (by decide), hrc12 .x10 (by decide), hrc11 .x10 (by decide),
        hrc10 .x10 (by decide), hrc9 .x10 (by decide), hrc8 .x10 (by decide), hrc7 .x10 (by decide),
        hx10_6, hx6_5, show rdW c4 (c.desc_ptr + 8 * 12) = rdW u2 (c.desc_ptr + 8 * 12) by unfold rdW MachineState.getMem; rw [hmc4, hmc3, hmc2, hmc1],
        hd_eq.2.2.2.2.2.2.2.2.2.2.2.2.1, hrc5 .x5 (by decide), hx5_4, hx5_3, hx5_2, hx5_1,
        hx26, hinv.hs4, hrc1 .x27 (by decide), hx27, hrc2 .x24 (by decide), hrc1 .x24 (by decide), hinv.hs8,
        bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' hmul_lt, bv64_add]; rfl
  have hc14_11 : c14.getReg .x11 = BitVec.ofNat 64 c.tmpNumPtr :=
    (hrc14 .x11 (by decide)).trans ((hrc13 .x11 (by decide)).trans ((hrc12 .x11 (by decide)).trans
      ((hrc11 .x11 (by decide)).trans ((hrc10 .x11 (by decide)).trans ((hrc9 .x11 (by decide)).trans ((hrc8 .x11 (by decide)).trans hx11_7))))))
  have hc14_12 : c14.getReg .x12 = BitVec.ofNat 64 c.tmpDenPtr := by
    rw [hrc14 .x12 (by decide), hrc13 .x12 (by decide), hrc12 .x12 (by decide), hrc11 .x12 (by decide),
        hrc10 .x12 (by decide), hx12_9, hrc8 .x11 (by decide), hx11_7, hx5_8,
        hrc7 .x21 (by decide), hrc6 .x21 (by decide), hrc5 .x21 (by decide), hrc4 .x21 (by decide),
        hrc3 .x21 (by decide), hrc2 .x21 (by decide), hrc1 .x21 (by decide), hinv.hs5,
        slli3_eq_mul8' (by have := ctx.hok.hL_bnd; omega), bv64_add]; rfl
  have hc14_13 : c14.getReg .x13 = BitVec.ofNat 64 c.L_in :=
    (hrc14 .x13 (by decide)).trans ((hrc13 .x13 (by decide)).trans ((hrc12 .x13 (by decide)).trans
      ((hrc11 .x13 (by decide)).trans (hx13_10.trans ((hrc9 .x21 (by decide)).trans ((hrc8 .x21 (by decide)).trans
        ((hrc7 .x21 (by decide)).trans ((hrc6 .x21 (by decide)).trans ((hrc5 .x21 (by decide)).trans
          ((hrc4 .x21 (by decide)).trans ((hrc3 .x21 (by decide)).trans ((hrc2 .x21 (by decide)).trans
            ((hrc1 .x21 (by decide)).trans hinv.hs5)))))))))))))
  have hc14_14 : c14.getReg .x14 = BitVec.ofNat 64 c.P_words :=
    (hrc14 .x14 (by decide)).trans ((hrc13 .x14 (by decide)).trans ((hrc12 .x14 (by decide)).trans
      (hx14_11.trans ((hrc10 .x22 (by decide)).trans ((hrc9 .x22 (by decide)).trans ((hrc8 .x22 (by decide)).trans
        ((hrc7 .x22 (by decide)).trans ((hrc6 .x22 (by decide)).trans ((hrc5 .x22 (by decide)).trans
          ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans
            ((hrc1 .x22 (by decide)).trans hinv.hs6)))))))))))))
  have hc14_15 : c14.getReg .x15 = BitVec.ofNat 64 c.L_MU :=
    (hrc14 .x15 (by decide)).trans ((hrc13 .x15 (by decide)).trans
      (hx15_12.trans ((hrc11 .x24 (by decide)).trans ((hrc10 .x24 (by decide)).trans ((hrc9 .x24 (by decide)).trans
        ((hrc8 .x24 (by decide)).trans ((hrc7 .x24 (by decide)).trans ((hrc6 .x24 (by decide)).trans
          ((hrc5 .x24 (by decide)).trans ((hrc4 .x24 (by decide)).trans ((hrc3 .x24 (by decide)).trans
            ((hrc2 .x24 (by decide)).trans ((hrc1 .x24 (by decide)).trans hinv.hs8)))))))))))))
  have hc14_16 : c14.getReg .x16 = BitVec.ofNat 64 c.divWorkPtr :=
    (hrc14 .x16 (by decide)).trans
      (hx16_13.trans ((hrc12 .x25 (by decide)).trans ((hrc11 .x25 (by decide)).trans ((hrc10 .x25 (by decide)).trans
        ((hrc9 .x25 (by decide)).trans ((hrc8 .x25 (by decide)).trans ((hrc7 .x25 (by decide)).trans
          ((hrc6 .x25 (by decide)).trans ((hrc5 .x25 (by decide)).trans ((hrc4 .x25 (by decide)).trans
            ((hrc3 .x25 (by decide)).trans ((hrc2 .x25 (by decide)).trans ((hrc1 .x25 (by decide)).trans hinv.hs9)))))))))))))
  have hnum_c14 : getS c14 c.tmpNumPtr c.L_in = cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)) :=
    (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_c14]).trans hnum_v
  have hden_c14_s : getS c14 c.tmpDenPtr c.L_in = cellIntVal s0 (c.detPtr (c.a + j + 1)) :=
    (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_c14]).trans hden_v
  have hden_pos0 : 0 < cellIntVal s0 (c.detPtr (c.a + j + 1)) := by
    have := ctx.hok.hdet_pos (j + 1) (by omega); rwa [← Nat.add_assoc] at this
  have hden_u := getU_eq_natAbs_of_getS_nonneg (by rw [hden_c14_s]; omega)
  have hden_eq : getU c14 c.tmpDenPtr c.L_in = (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs := by
    rw [hden_u.1, hden_c14_s]
  have hfit_s := ctx.hok.hfit_MU i j hj hi
  have hfit_u : bareissRoundU c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j))).natAbs
      (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs < 2 ^ (64 * c.L_MU) :=
    lt_of_lt_of_le hfit_s (Nat.pow_le_pow_right (by decide) (by omega))
  have hle_ij : (i * c.k + j) * c.L_MU + c.L_MU ≤ c.k * c.k * c.L_MU :=
    cb_slot2d_end_le hi (by omega)
  have hdisj_ms_ij : c.muOutPtr i j + 8 * c.L_MU ≤ c.scratch ∨
      c.scratch + 8 * cellBareissScratchWords c.L_in c.P_words ≤ c.muOutPtr i j := by
    dsimp only [CellBareissCfg.muOutPtr] at *
    rcases ctx.hok.hdisj_MS with h | h <;> [left; right] <;> omega
  obtain ⟨d1, rd1, hpd1, hfull1, hmem1, _, hneg1⟩ := bareissDivRoundS_spec (cbSlice_div ctx.hsl)
    (ctx.buf_muOut (r := i) (col := j) hi (by omega)) ctx.buf_tmpNum.toRead ctx.buf_tmpDen.toRead ctx.buf_divWork
    (by dsimp only [CellBareissCfg.tmpNumPtr, cellBareissScratchWords, divWorkWords] at *; rcases hdisj_ms_ij with h | h <;> omega)
    (by dsimp only [CellBareissCfg.tmpDenPtr, cellBareissScratchWords, divWorkWords] at *; rcases hdisj_ms_ij with h | h <;> omega)
    (by dsimp only [CellBareissCfg.divWorkPtr, cellBareissScratchWords, divWorkWords] at *; rcases hdisj_ms_ij with h | h <;> omega)
    (Or.inr (by unfold CellBareissCfg.tmpNumPtr CellBareissCfg.divWorkPtr; omega))
    (Or.inr (by unfold CellBareissCfg.tmpDenPtr CellBareissCfg.divWorkPtr; omega))
    ctx.hok.hLin_pos ctx.hok.hLMU_pos (by have := ctx.hok.hL_bnd; omega)
    (by have := ctx.hbase; unfold cbOffDiv; omega)
    (by rw [hden_eq]; omega) hden_u.2
    (by rw [hnum_c14, hden_eq]; exact hfit_u)
    (pcAt_aligned4 (base + 101)) hpc14 (by rw [hx1_14])
    hc14_10 hc14_11 hc14_12 hc14_13 hc14_14 hc14_15 hc14_16
  have hmem_step : MemExcept u2 d1 (fun a => InRange a (c.muOutPtr i j) (c.muOutPtr i j + 8 * c.L_MU) ∨
      InRange a c.divWorkPtr (c.divWorkPtr + 8 * divWorkWords c.L_in c.P_words)) :=
    (MemExcept.of_mem_eq hm_c14 _).trans hmem1
  have hmem_mod : MemExcept u2 d1 c.ModRange := hmem_step.mono fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; left; dsimp only [InRange, CellBareissCfg.muOutPtr] at *; omega
    · right; right; dsimp only [InRange, CellBareissCfg.divWorkPtr, cellBareissScratchWords] at *; omega
  have hinv_d1 : CBInv c s0 d1 := hinv.preserve
    (fun r hr h1 _ _ => (hfull1 r (Or.inr hr)).trans (hc14_cs r hr h1))
    (fun q hq => hmem_step.rdW_eq (by have := ctx.hok.hscratch.lt_pow64; dsimp only [cellBareissScratchWords, divWorkWords] at *; omega) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · dsimp only [cellBareissScratchWords, divWorkWords] at *; rcases hdisj_ms_ij with h | h <;> omega
      · unfold CellBareissCfg.divWorkPtr at h1; omega))
    hmem_mod
  have r_pre := ((((((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9).thenDo rc10).thenDo rc11).thenDo rc12).thenDo rc13).thenDo rc14
  exact ⟨d1, ((GuardedRunsLe.of_exact r_pre).thenDo rd1).mono (by omega) (by omega),
    hpd1, (hfull1 .x26 (by decide)).trans ((hc14_cs .x26 (by decide) (by decide)).trans hx26),
    (hfull1 .x27 (by decide)).trans ((hc14_cs .x27 (by decide) (by decide)).trans hx27),
    hmem_step, hinv_d1, by rw [hneg1 (by rw [hnum_c14, hden_eq]; exact hfit_s), hnum_c14, hden_eq]⟩

/-- Part 3c (`101..116`): mirror `MU_out[j, i] := MU_out[i, j]` via `biCopyCode`, increment `j`, loop. -/
private theorem cb_mu_mirror_part {regions image base c s0 d1 i j}
    (ctx : CBCtx regions image base c s0) (hi : i < c.k) (hj : j < i)
    (hpc : d1.pc = pcAt (base + 101))
    (hx26 : d1.getReg .x26 = BitVec.ofNat 64 i) (hx27 : d1.getReg .x27 = BitVec.ofNat 64 j)
    (hinv : CBInv c s0 d1) :
    ∃ d2 : State,
      GuardedRunsLe regions image d1 d2 (23 + 8 * c.L_MU) (23 + 8 * c.L_MU) ∧
      d2.pc = pcAt (base + 64) ∧
      d2.getReg .x26 = BitVec.ofNat 64 i ∧ d2.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      MemOnlyIn d1 d2 (c.muOutPtr j i) (c.muOutPtr j i + 8 * c.L_MU) ∧
      CBInv c s0 d2 ∧
      getS d2 (c.muOutPtr j i) c.L_MU = getS d1 (c.muOutPtr i j) c.L_MU ∧
      getS d2 (c.muOutPtr i j) c.L_MU = getS d1 (c.muOutPtr i j) c.L_MU := by
  have hsl := cbSlice_p2 ctx.hsl
  have hd_eq := hinv.desc_eq ctx
  obtain ⟨e1, re1, hpe1, hme1, hx5_1, hre1⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 40) (by decide) hpc) hpc (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx5_2, hre2⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 41) (by decide) hpe1) hpe1 (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx5_3, hre3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 42) (by decide) hpe2) hpe2 (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx5_4, hre4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 43) (by decide) hpe3) hpe3 (by decide)
  obtain ⟨e5, re5, hpe5, hme5, hx6_5, hre5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 44) (by decide) hpe4) hpe4 ctx.hok.hdesc (i := 12) (by decide) (by rw [hre4 .x8 (by decide), hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hinv.hs0]; exact bv64_add_sext12_nat (off := 96) (by decide)) (by decide)
  obtain ⟨e6, re6, hpe6, hme6, hx10_6, hre6⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 45) (by decide) hpe5) hpe5 (by decide)
  obtain ⟨e7, re7, hpe7, hme7, hx5_7, hre7⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 46) (by decide) hpe6) hpe6 (by decide)
  obtain ⟨e8, re8, hpe8, hme8, hx5_8, hre8⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 47) (by decide) hpe7) hpe7 (by decide)
  obtain ⟨e9, re9, hpe9, hme9, hx5_9, hre9⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 48) (by decide) hpe8) hpe8 (by decide)
  obtain ⟨e10, re10, hpe10, hme10, hx5_10, hre10⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 49) (by decide) hpe9) hpe9 (by decide)
  obtain ⟨e11, re11, hpe11, hme11, hx11_11, hre11⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 50) (by decide) hpe10) hpe10 (by decide)
  obtain ⟨e12, re12, hpe12, hme12, hx12_12, hre12⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 51) (by decide) hpe11) hpe11 (by decide)
  obtain ⟨e13, re13, hpe13, hme13, hx1_13, hre13⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 52) (by decide) hpe12) hpe12 (cb_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm_e13 : e13.mem = d1.mem := hme13.trans (hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))))
  have he13_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → e13.getReg r = d1.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hre13 r h1).trans ((hre12 r hn.2.2.2.2).trans ((hre11 r hn.2.2.2.1).trans ((hre10 r hn.1).trans
      ((hre9 r hn.1).trans ((hre8 r hn.1).trans ((hre7 r hn.1).trans ((hre6 r hn.2.2.1).trans
        ((hre5 r hn.2.1).trans ((hre4 r hn.1).trans ((hre3 r hn.1).trans ((hre2 r hn.1).trans (hre1 r hn.1))))))))))))
  have hlt_mu_idx : ∀ r col, r < c.k → col < c.k → (r * c.k + col) * c.L_MU < 2 ^ 61 := fun r col hr hcol =>
    cb_slot2d_lt_pow61 hr hcol (by have := ctx.hok.hak; have := ctx.hok.hk_bnd; omega)
      (by have := ctx.hok.hL_bnd; omega)
  have hx6_v : e5.getReg .x6 = BitVec.ofNat 64 c.MU_out := by
    rw [hx6_5, show rdW e4 (c.desc_ptr + 8 * 12) = rdW d1 (c.desc_ptr + 8 * 12) by unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1]]
    exact hd_eq.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he13_10 : e13.getReg .x10 = BitVec.ofNat 64 (c.muOutPtr j i) := by
    rw [hre13 .x10 (by decide), hre12 .x10 (by decide), hre11 .x10 (by decide), hre10 .x10 (by decide),
        hre9 .x10 (by decide), hre8 .x10 (by decide), hre7 .x10 (by decide), hx10_6, hx6_v,
        hre5 .x5 (by decide), hx5_4, hx5_3, hx5_2, hx5_1, hx27, hinv.hs4,
        hre1 .x26 (by decide), hx26, hre2 .x24 (by decide), hre1 .x24 (by decide), hinv.hs8,
        bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' (hlt_mu_idx j i (by omega) hi), bv64_add]; rfl
  have he13_11 : e13.getReg .x11 = BitVec.ofNat 64 (c.muOutPtr i j) := by
    rw [hre13 .x11 (by decide), hre12 .x11 (by decide), hx11_11,
        hre10 .x6 (by decide), hre9 .x6 (by decide), hre8 .x6 (by decide), hre7 .x6 (by decide),
        hre6 .x6 (by decide), hx6_v, hx5_10, hx5_9, hx5_8, hx5_7,
        hre6 .x26 (by decide), hre5 .x26 (by decide), hre4 .x26 (by decide), hre3 .x26 (by decide), hre2 .x26 (by decide), hre1 .x26 (by decide), hx26,
        hre6 .x20 (by decide), hre5 .x20 (by decide), hre4 .x20 (by decide), hre3 .x20 (by decide), hre2 .x20 (by decide), hre1 .x20 (by decide), hinv.hs4,
        hre7 .x27 (by decide), hre6 .x27 (by decide), hre5 .x27 (by decide), hre4 .x27 (by decide), hre3 .x27 (by decide), hre2 .x27 (by decide), hre1 .x27 (by decide), hx27,
        hre8 .x24 (by decide), hre7 .x24 (by decide), hre6 .x24 (by decide), hre5 .x24 (by decide), hre4 .x24 (by decide), hre3 .x24 (by decide), hre2 .x24 (by decide), hre1 .x24 (by decide), hinv.hs8,
        bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' (hlt_mu_idx i j hi (by omega)), bv64_add]; rfl
  have he13_12 : e13.getReg .x12 = BitVec.ofNat 64 c.L_MU :=
    (hre13 .x12 (by decide)).trans (hx12_12.trans ((hre11 .x24 (by decide)).trans ((hre10 .x24 (by decide)).trans
      ((hre9 .x24 (by decide)).trans ((hre8 .x24 (by decide)).trans ((hre7 .x24 (by decide)).trans ((hre6 .x24 (by decide)).trans
        ((hre5 .x24 (by decide)).trans ((hre4 .x24 (by decide)).trans ((hre3 .x24 (by decide)).trans
          ((hre2 .x24 (by decide)).trans ((hre1 .x24 (by decide)).trans hinv.hs8))))))))))))
  have hdisj_ij : c.muOutPtr j i + 8 * c.L_MU ≤ c.muOutPtr i j ∨
      c.muOutPtr i j + 8 * c.L_MU ≤ c.muOutPtr j i :=
    mu_slot_disj hi (by omega) (Or.inl (by omega))
  have hret114 : 0x1000 + 4 * (base + 114) < 2 ^ 64 := cb_ret_lt ctx.hbase (by decide)
  obtain ⟨cp, rcp, hpcp, hntcp, hmcp, hvalcp⟩ := biCopy_spec (ret := base + 114) (cbSlice_copy ctx.hsl)
    (ctx.buf_muOut (r := j) (col := i) (by omega) hi) (ctx.buf_muOut (r := i) (col := j) hi (by omega)).toRead
    (Or.inr hdisj_ij) (by have := ctx.hok.hL_bnd; omega) hret114 hpe13
    (by rw [hx1_13]) he13_10 he13_11 he13_12
  have hcp_27 : cp.getReg .x27 = BitVec.ofNat 64 j :=
    (hntcp .x27 (by decide)).trans ((he13_cs .x27 (by decide) (by decide)).trans hx27)
  obtain ⟨f1, rf1, hpf1, hmf1, hx27_1, hrf1⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 53) (by decide) hpcp) hpcp (by decide) hcp_27 (by decide)
  obtain ⟨f2, rf2, hpf2, hmf2, hrf2⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 54) (by decide) hpf1) hpf1 (cb_pcAt_jl base (by omega) (by decide) (by decide))
  have hmem_only : MemOnlyIn d1 f2 (c.muOutPtr j i) (c.muOutPtr j i + 8 * c.L_MU) :=
    ((MemOnlyIn.of_mem_eq hm_e13 _ _).trans hmcp).trans (MemOnlyIn.of_mem_eq (hmf2.trans hmf1) _ _)
  have hle_ji : (j * c.k + i) * c.L_MU + c.L_MU ≤ c.k * c.k * c.L_MU :=
    cb_slot2d_end_le (by omega) hi
  have hdisj_ms_ji : c.muOutPtr j i + 8 * c.L_MU ≤ c.scratch ∨
      c.scratch + 8 * cellBareissScratchWords c.L_in c.P_words ≤ c.muOutPtr j i := by
    dsimp only [CellBareissCfg.muOutPtr] at *
    rcases ctx.hok.hdisj_MS with h | h <;> [left; right] <;> omega
  have hinv_f2 : CBInv c s0 f2 := hinv.preserve
    (fun r hr h1 _ h27 => (hrf2 r).trans ((hrf1 r h27).trans ((hntcp r (isNotTemp_of_isFullCalleeSaved (Or.inr hr))).trans (he13_cs r hr h1))))
    (fun q hq => hmem_only.rdW_eq (by have := ctx.hok.hscratch.lt_pow64; dsimp only [cellBareissScratchWords, divWorkWords] at *; omega)
      (by dsimp only [cellBareissScratchWords, divWorkWords] at *; rcases hdisj_ms_ji with h | h <;> omega))
    (MemExcept.of_memOnlyIn hmem_only fun _ h1 h2 => Or.inr (Or.inl ⟨by dsimp only [CellBareissCfg.muOutPtr] at *; omega, by
      dsimp only [CellBareissCfg.muOutPtr] at *; omega⟩))
  have hgs_ji : getS f2 (c.muOutPtr j i) c.L_MU = getS d1 (c.muOutPtr i j) c.L_MU := by
    apply cb_getS_eq_of_rdW_eq; intro l hl
    calc rdW f2 (c.muOutPtr j i + 8 * l) = rdW cp (c.muOutPtr j i + 8 * l) := by unfold rdW MachineState.getMem; rw [hmf2, hmf1]
      _ = rdW e13 (c.muOutPtr i j + 8 * l) := hvalcp l hl
      _ = rdW d1 (c.muOutPtr i j + 8 * l) := by unfold rdW MachineState.getMem; rw [hm_e13]
  have hgs_ij : getS f2 (c.muOutPtr i j) c.L_MU = getS d1 (c.muOutPtr i j) c.L_MU :=
    getS_congr fun l hl => hmem_only.rdW_eq (by have := (ctx.buf_muOut (r := i) (col := j) hi (by omega)).lt_pow64; dsimp only [CellBareissCfg.muOutPtr] at *; omega)
      (by rcases hdisj_ij with h | h <;> omega)
  have r_pre := (((((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11).thenDo re12).thenDo re13
  exact ⟨f2, (((GuardedRunsLe.of_exact r_pre).thenDo rcp).thenDo (GuardedRunsLe.of_exact (rf1.thenDo rf2))).mono (by omega) (by omega),
    hpf2, (hrf2 .x26).trans ((hrf1 .x26 (by decide)).trans ((hntcp .x26 (by decide)).trans ((he13_cs .x26 (by decide) (by decide)).trans hx26))),
    (hrf2 .x27).trans hx27_1, hmem_only, hinv_f2, hgs_ji, hgs_ij⟩

/-- Part 3 (`61..118`): nested `MU_out` loop writing BOTH lower `(i, j)` and upper `(j, i)` triangles
without disturbing `D_out`! -/
private theorem cb_mu_loop {regions image base c s0 s3}
    (ctx : CBCtx regions image base c s0) (hpc : s3.pc = pcAt (base + 61)) (hinv : CBInv c s0 s3) :
    ∃ s4 : State,
      GuardedRunsLe regions image s3 s4
        (2 + c.k * 5 + c.k * c.k * (65 + 8 * c.L_MU + 2 * digit32UnpackCyc c.L_in + divRoundSCyc c.L_in c.P_words c.L_MU))
        (2 + c.k * 5 + c.k * c.k * (65 + 8 * c.L_MU + 2 * digit32UnpackCyc c.L_in + divRoundSCyc c.L_in c.P_words c.L_MU)) ∧
      s4.pc = pcAt (base + 118) ∧ CBInv c s0 s4 ∧
      (∀ i, i < c.k → getU s4 (c.dOutPtr i) c.L_D = getU s3 (c.dOutPtr i) c.L_D) ∧
      (∀ i j, j < i → i < c.k →
        getS s4 (c.muOutPtr i j) c.L_MU =
          bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)))
            (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs ∧
        getS s4 (c.muOutPtr j i) c.L_MU =
          bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)))
            (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs) := by
  have hsl := cbSlice_p2 ctx.hsl
  set innerCyc := 65 + 8 * c.L_MU + 2 * digit32UnpackCyc c.L_in + divRoundSCyc c.L_in c.P_words c.L_MU
  obtain ⟨u0, r0, hp0, hm0, hx26_0, hr0⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc) hpc (by decide)
  rw [sext12_zero] at hx26_0
  have hinv0 : CBInv c s0 u0 := hinv.preserve (fun r _ _ h26 _ => hr0 r h26)
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm0]) (MemExcept.of_mem_eq hm0 _)
  let OutInv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 62) ∧ st.getReg .x26 = BitVec.ofNat 64 i ∧ CBInv c s0 st ∧
    (∀ q, q < c.k → getU st (c.dOutPtr q) c.L_D = getU s3 (c.dOutPtr q) c.L_D) ∧
    (∀ r col, col < r → r < i →
      getS st (c.muOutPtr r col) c.L_MU =
        bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + r) (c.a + col)))
          (cellIntVal s0 (c.detPtr (c.a + col + 1))).natAbs ∧
      getS st (c.muOutPtr col r) c.L_MU =
        bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + r) (c.a + col)))
          (cellIntVal s0 (c.detPtr (c.a + col + 1))).natAbs)
  have h0 : OutInv 0 u0 := ⟨hp0, hx26_0, hinv0,
    fun _ _ => getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm0],
    fun _ _ _ hr => absurd hr (Nat.not_lt_zero _)⟩
  have hstep_out : ∀ i st, i < c.k → OutInv i st →
      ∃ b4, GuardedRunsLe regions image st b4 (5 + c.k * innerCyc) (5 + c.k * innerCyc) ∧
        True ∧ OutInv (i + 1) b4 := fun i st hi ⟨hp, hx, hin, hDp, hMUp⟩ => by
        have hk_lt : c.k < 2 ^ 64 := by have := ctx.hok.hak; have := ctx.hok.hk_bnd; omega
        have hlt_i : (st.getReg .x26).toNat < (st.getReg .x20).toNat := by
          rw [hx, hin.hs4, bv64_toNat_eq (by omega), bv64_toNat_eq hk_lt]; exact hi
        obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp) hp hlt_i
        obtain ⟨a2, ra2, hpa2, hma2, hx27_0, hra2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hpa1) hpa1 (by decide)
        rw [sext12_zero] at hx27_0
        have hm_a2 : a2.mem = st.mem := hma2.trans hma1
        have hinv_a2 : CBInv c s0 a2 := hin.preserve (fun r _ _ _ h27 => (hra2 r h27).trans (hra1 r))
          (fun _ _ => by unfold rdW MachineState.getMem; rw [hm_a2]) (MemExcept.of_mem_eq hm_a2 _)
        let InInv : Nat → State → Prop := fun j t =>
          t.pc = pcAt (base + 64) ∧ t.getReg .x26 = BitVec.ofNat 64 i ∧ t.getReg .x27 = BitVec.ofNat 64 j ∧
          CBInv c s0 t ∧
          (∀ q, q < c.k → getU t (c.dOutPtr q) c.L_D = getU s3 (c.dOutPtr q) c.L_D) ∧
          (∀ r col, col < r → (r < i ∨ (r = i ∧ col < j)) →
            getS t (c.muOutPtr r col) c.L_MU =
              bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + r) (c.a + col)))
                (cellIntVal s0 (c.detPtr (c.a + col + 1))).natAbs ∧
            getS t (c.muOutPtr col r) c.L_MU =
              bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + r) (c.a + col)))
                (cellIntVal s0 (c.detPtr (c.a + col + 1))).natAbs)
        have hin0 : InInv 0 a2 := ⟨hpa2, (hra2 .x26 (by decide)).trans ((hra1 .x26).trans hx), hx27_0, hinv_a2,
          fun q hq => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_a2]).trans (hDp q hq),
          fun r col hcr hrc => by
            rcases hrc with hr | ⟨_, hcol⟩
            · have hcon1 := getS_congr (s := st) (s' := a2) (ptr := c.muOutPtr r col) (L := c.L_MU) fun _ _ => by unfold rdW MachineState.getMem; rw [hm_a2]
              have hcon2 := getS_congr (s := st) (s' := a2) (ptr := c.muOutPtr col r) (L := c.L_MU) fun _ _ => by unfold rdW MachineState.getMem; rw [hm_a2]
              rw [hcon1, hcon2]; exact hMUp r col hcr hr
            · omega⟩
        have hstep_in : ∀ j t, j < i → InInv j t →
            ∃ t3, GuardedRunsLe regions image t t3 innerCyc innerCyc ∧ True ∧ InInv (j + 1) t3 :=
          fun j t hj ⟨hpt, hx26t, hx27t, hint, hDt, hMUt⟩ => by
              obtain ⟨t1, rt1, hpt1, hx26_1, hx27_1, hmt1, hint1, hnv1, hdv1⟩ :=
                cb_mu_unpack_pair ctx hi hj hpt hx26t hx27t hint
              obtain ⟨t2, rt2, hpt2, hx26_2, hx27_2, hmt2, hint2, hval2⟩ :=
                cb_mu_div_part ctx hi hj hpt1 hx26_1 hx27_1 hint1 hnv1 hdv1
              obtain ⟨t3, rt3, hpt3, hx26_3, hx27_3, hmt3, hint3, hji3, hij3⟩ :=
                cb_mu_mirror_part ctx hi hj hpt2 hx26_2 hx27_2 hint2
              have hD_pres : ∀ q, q < c.k → getU t3 (c.dOutPtr q) c.L_D = getU s3 (c.dOutPtr q) c.L_D := fun q hq => by
                have hle_q : q * c.L_D + c.L_D ≤ c.k * c.L_D := cb_slot1d_end_le hq
                have hdisj_dm : c.dOutPtr q + 8 * c.L_D ≤ c.MU_out ∨ c.MU_out + 8 * (c.k * c.k * c.L_MU) ≤ c.dOutPtr q := by
                  dsimp only [CellBareissCfg.dOutPtr] at *
                  rcases ctx.hok.hdisj_DM with h | h <;> [left; right] <;> omega
                have hdisj_ds : c.dOutPtr q + 8 * c.L_D ≤ c.scratch ∨ c.scratch + 8 * cellBareissScratchWords c.L_in c.P_words ≤ c.dOutPtr q := by
                  dsimp only [CellBareissCfg.dOutPtr] at *
                  rcases ctx.hok.hdisj_DS with h | h <;> [left; right] <;> omega
                have hle_ij : (i * c.k + j) * c.L_MU + c.L_MU ≤ c.k * c.k * c.L_MU := cb_slot2d_end_le hi (by omega)
                have hle_ji : (j * c.k + i) * c.L_MU + c.L_MU ≤ c.k * c.k * c.L_MU := cb_slot2d_end_le (by omega) hi
                have hcon := getU_congr (s := t) (s' := t3) (ptr := c.dOutPtr q) (L := c.L_D) fun l hl => by
                  have hlt64 : c.dOutPtr q + 8 * l < 2 ^ 64 := by have := (ctx.buf_dOut (i := q) hq).lt_pow64; dsimp only [CellBareissCfg.dOutPtr] at *; omega
                  have e3 := hmt3.rdW_eq hlt64 (by dsimp only [CellBareissCfg.muOutPtr] at *; rcases hdisj_dm with h | h <;> omega)
                  have e2 := hmt2.rdW_eq hlt64 (by
                    rintro (⟨p1, p2⟩ | ⟨p1, p2⟩)
                    · dsimp only [CellBareissCfg.muOutPtr] at *; rcases hdisj_dm with h | h <;> omega
                    · dsimp only [CellBareissCfg.divWorkPtr, cellBareissScratchWords] at *; rcases hdisj_ds with h | h <;> omega)
                  have e1 := hmt1.rdW_eq hlt64 (by dsimp only [CellBareissCfg.tmpNumPtr, cellBareissScratchWords, divWorkWords] at *; rcases hdisj_ds with h | h <;> omega)
                  exact e3.trans (e2.trans e1)
                exact hcon.trans (hDt q hq)
              have hMU_pres : ∀ r col, col < r → (r < i ∨ (r = i ∧ col < j + 1)) →
                  getS t3 (c.muOutPtr r col) c.L_MU =
                    bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + r) (c.a + col)))
                      (cellIntVal s0 (c.detPtr (c.a + col + 1))).natAbs ∧
                  getS t3 (c.muOutPtr col r) c.L_MU =
                    bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + r) (c.a + col)))
                      (cellIntVal s0 (c.detPtr (c.a + col + 1))).natAbs := fun r col hcr hrc => by
                by_cases hcur : r = i ∧ col = j
                · rcases hcur with ⟨rfl, rfl⟩
                  exact ⟨hij3.trans hval2, hji3.trans hval2⟩
                · have hold : r < i ∨ (r = i ∧ col < j) := by omega
                  have hrk : r < c.k := by omega
                  have hck : col < c.k := by omega
                  have hpres_slot : ∀ p q, p < c.k → q < c.k → (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) →
                      getS t3 (c.muOutPtr p q) c.L_MU = getS t (c.muOutPtr p q) c.L_MU := fun p q hp' hq' hne1 hne2 => by
                    have hdisj1 := mu_slot_disj (muBase := c.MU_out) (L := c.L_MU) hq' (by omega : j < c.k) hne1
                    have hdisj2 := mu_slot_disj (muBase := c.MU_out) (L := c.L_MU) hq' hi hne2
                    have hle_pq : (p * c.k + q) * c.L_MU + c.L_MU ≤ c.k * c.k * c.L_MU := cb_slot2d_end_le hp' hq'
                    have hdisj_s : c.muOutPtr p q + 8 * c.L_MU ≤ c.scratch ∨
                        c.scratch + 8 * cellBareissScratchWords c.L_in c.P_words ≤ c.muOutPtr p q := by
                      dsimp only [CellBareissCfg.muOutPtr] at *
                      rcases ctx.hok.hdisj_MS with h | h <;> [left; right] <;> omega
                    exact getS_congr fun l hl => by
                      have hlt64 : c.muOutPtr p q + 8 * l < 2 ^ 64 := by have := (ctx.buf_muOut (r := p) (col := q) hp' hq').lt_pow64; dsimp only [CellBareissCfg.muOutPtr] at *; omega
                      have e3 := hmt3.rdW_eq hlt64 (by dsimp only [CellBareissCfg.muOutPtr] at *; rcases hdisj2 with h | h <;> omega)
                      have e2 := hmt2.rdW_eq hlt64 (by
                        rintro (⟨p1, p2⟩ | ⟨p1, p2⟩)
                        · dsimp only [CellBareissCfg.muOutPtr] at *; rcases hdisj1 with h | h <;> omega
                        · dsimp only [CellBareissCfg.divWorkPtr, cellBareissScratchWords] at *; rcases hdisj_s with h | h <;> omega)
                      have e1 := hmt1.rdW_eq hlt64 (by dsimp only [CellBareissCfg.tmpNumPtr, cellBareissScratchWords, divWorkWords] at *; rcases hdisj_s with h | h <;> omega)
                      exact e3.trans (e2.trans e1)
                  have hne_rc_ij : r ≠ i ∨ col ≠ j := by by_cases h : r = i <;> [right; left] <;> omega
                  have hne_rc_ji : r ≠ j ∨ col ≠ i := by right; omega
                  have hne_cr_ij : col ≠ i ∨ r ≠ j := by left; omega
                  have hne_cr_ji : col ≠ j ∨ r ≠ i := by by_cases h : r = i <;> [left; right] <;> omega
                  rw [hpres_slot r col hrk hck hne_rc_ij hne_rc_ji, hpres_slot col r hck hrk hne_cr_ij hne_cr_ji]
                  exact hMUt r col hcr hold
              exact ⟨t3, ((rt1.thenDo rt2).thenDo rt3).mono (by omega) (by omega), trivial, hpt3, hx26_3, hx27_3, hint3, hD_pres, hMU_pres⟩
        obtain ⟨b1, rin, _, hpb1, hx26_b1, hx27_b1, hinv_b1, hD_b1, hMU_b1⟩ :=
          GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) i hstep_in hin0
        have hge_j : (b1.getReg .x26).toNat ≤ (b1.getReg .x27).toNat := by rw [hx26_b1, hx27_b1]
        obtain ⟨b2, rb2, hpb2, hmb2, hrb2⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hpb1) hpb1 hge_j (cb_pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨b3, rb3, hpb3, hmb3, hx26_b3, hrb3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 55) (by decide) hpb2) hpb2 (by decide) ((hrb2 .x26).trans hx26_b1) (by decide)
        obtain ⟨b4, rb4, hpb4, hmb4, hrb4⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 56) (by decide) hpb3) hpb3 (cb_pcAt_jl base (by omega) (by decide) (by decide))
        have hm_b4 : b4.mem = b1.mem := hmb4.trans (hmb3.trans hmb2)
        have hinv_b4 : CBInv c s0 b4 := hinv_b1.preserve (fun r _ _ h26 _ => (hrb4 r).trans ((hrb3 r h26).trans (hrb2 r)))
          (fun _ _ => by unfold rdW MachineState.getMem; rw [hm_b4]) (MemExcept.of_mem_eq hm_b4 _)
        have hcyc_le : i * innerCyc ≤ c.k * innerCyc := Nat.mul_le_mul_right _ (by omega)
        exact ⟨b4, (((GuardedRunsLe.of_exact (ra1.thenDo ra2)).thenDo rin).thenDo (GuardedRunsLe.of_exact ((rb2.thenDo rb3).thenDo rb4))).mono (by omega) (by omega),
          trivial, hpb4, (hrb4 .x26).trans hx26_b3, hinv_b4,
          fun q hq => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_b4]).trans (hD_b1 q hq),
          fun r col hcr hr => by
            have hcon1 := getS_congr (s := b1) (s' := b4) (ptr := c.muOutPtr r col) (L := c.L_MU) fun _ _ => by unfold rdW MachineState.getMem; rw [hm_b4]
            have hcon2 := getS_congr (s := b1) (s' := b4) (ptr := c.muOutPtr col r) (L := c.L_MU) fun _ _ => by unfold rdW MachineState.getMem; rw [hm_b4]
            rw [hcon1, hcon2]; exact hMU_b1 r col hcr (by by_cases hri : r = i <;> [right; left] <;> omega)⟩
  obtain ⟨u1, rloop, _, hp1, hx26_1, hinv1, hD1, hMU1⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) c.k hstep_out h0
  have hge_i : (u1.getReg .x20).toNat ≤ (u1.getReg .x26).toNat := by rw [hx26_1, hinv1.hs4]
  obtain ⟨u2, rex, hp2, hm2, hr2⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 hge_i (cb_pcAt_br base (by omega) (by decide) (by decide))
  have hinv2 : CBInv c s0 u2 := hinv1.preserve (fun r _ _ _ _ => hr2 r)
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm2]) (MemExcept.of_mem_eq hm2 _)
  have hcyc_eq : c.k * (5 + c.k * innerCyc) = c.k * 5 + c.k * c.k * innerCyc := by ring
  refine ⟨u2, (((GuardedRunsLe.of_exact r0).thenDo rloop).thenDo (GuardedRunsLe.of_exact rex)).mono (by omega) (by omega),
    hp2, hinv2,
    fun i hi => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm2]).trans (hD1 i hi),
    fun i j hj hi => by
      have h1 := getS_congr (s := u1) (s' := u2) (ptr := c.muOutPtr i j) (L := c.L_MU) fun _ _ => by unfold rdW MachineState.getMem; rw [hm2]
      have h2 := getS_congr (s := u1) (s' := u2) (ptr := c.muOutPtr j i) (L := c.L_MU) fun _ _ => by unfold rdW MachineState.getMem; rw [hm2]
      rw [h1, h2]; exact hMU1 i j hj hi⟩

/-- Part 4 (`118..131`, 13 steps): restore `ra, s0, s2..s11`, and `s1` LAST from `scratch[0..12]`. -/
private theorem cb_epilogue {regions image base c s0 s4}
    (ctx : CBCtx regions image base c s0) (hpc : s4.pc = pcAt (base + 118)) (hinv : CBInv c s0 s4) :
    ∃ s5 : State, GuardedRuns regions image s4 s5 13 13 ∧
      s5.pc = pcAt (base + 131) ∧ s5.mem = s4.mem ∧
      ∀ r, IsCalleeSaved r → s5.getReg r = s0.getReg r := by
  have hsl := cbSlice_p2 ctx.hsl
  have hld_addr : ∀ (q : Nat) (hq : q < 13),
      BitVec.ofNat 64 c.scratch + signExtend12 (BitVec.ofNat 12 (8 * q)) =
        BitVec.ofNat 64 (c.scratch + 8 * q) := fun q hq => bv64_add_sext12_nat (by omega)
  have hs_n : 13 ≤ cellBareissScratchWords c.L_in c.P_words := by unfold cellBareissScratchWords; omega
  obtain ⟨u1, r1, hp1, hm1, hx1, hr1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 57) (by decide) hpc) hpc ctx.hok.hscratch.toRead (i := 0) (by omega) (by rw [hinv.hs1]; exact hld_addr 0 (by decide)) (by decide)
  obtain ⟨u2, r2, hp2, hm2, hx8, hr2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 58) (by decide) hp1) hp1 ctx.hok.hscratch.toRead (i := 1) (by omega) (by rw [hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 1 (by decide)) (by decide)
  obtain ⟨u3, r3, hp3, hm3, hx18, hr3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 59) (by decide) hp2) hp2 ctx.hok.hscratch.toRead (i := 3) (by omega) (by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 3 (by decide)) (by decide)
  obtain ⟨u4, r4, hp4, hm4, hx19, hr4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 60) (by decide) hp3) hp3 ctx.hok.hscratch.toRead (i := 4) (by omega) (by rw [hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 4 (by decide)) (by decide)
  obtain ⟨u5, r5, hp5, hm5, hx20, hr5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 61) (by decide) hp4) hp4 ctx.hok.hscratch.toRead (i := 5) (by omega) (by rw [hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 5 (by decide)) (by decide)
  obtain ⟨u6, r6, hp6, hm6, hx21, hr6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 62) (by decide) hp5) hp5 ctx.hok.hscratch.toRead (i := 6) (by omega) (by rw [hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 6 (by decide)) (by decide)
  obtain ⟨u7, r7, hp7, hm7, hx22, hr7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 63) (by decide) hp6) hp6 ctx.hok.hscratch.toRead (i := 7) (by omega) (by rw [hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 7 (by decide)) (by decide)
  obtain ⟨u8, r8, hp8, hm8, hx23, hr8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 64) (by decide) hp7) hp7 ctx.hok.hscratch.toRead (i := 8) (by omega) (by rw [hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 8 (by decide)) (by decide)
  obtain ⟨u9, r9, hp9, hm9, hx24, hr9⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 65) (by decide) hp8) hp8 ctx.hok.hscratch.toRead (i := 9) (by omega) (by rw [hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 9 (by decide)) (by decide)
  obtain ⟨u10, r10, hp10, hm10, hx25, hr10⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 66) (by decide) hp9) hp9 ctx.hok.hscratch.toRead (i := 10) (by omega) (by rw [hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 10 (by decide)) (by decide)
  obtain ⟨u11, r11, hp11, hm11, hx26, hr11⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 67) (by decide) hp10) hp10 ctx.hok.hscratch.toRead (i := 11) (by omega) (by rw [hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 11 (by decide)) (by decide)
  obtain ⟨u12, r12, hp12, hm12, hx27, hr12⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 68) (by decide) hp11) hp11 ctx.hok.hscratch.toRead (i := 12) (by omega) (by rw [hr11 .x9 (by decide), hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 12 (by decide)) (by decide)
  obtain ⟨u13, r13, hp13, hm13, hx9, hr13⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 69) (by decide) hp12) hp12 ctx.hok.hscratch.toRead (i := 2) (by omega) (by rw [hr12 .x9 (by decide), hr11 .x9 (by decide), hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 2 (by decide)) (by decide)
  have hm_all : u13.mem = s4.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))
  have r13_all := (((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13
  refine ⟨u13, r13_all, hp13, hm_all, fun r hr => ?_⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hr13 .x1 (by decide), hr12 .x1 (by decide), hr11 .x1 (by decide), hr10 .x1 (by decide), hr9 .x1 (by decide), hr8 .x1 (by decide), hr7 .x1 (by decide), hr6 .x1 (by decide), hr5 .x1 (by decide), hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hx1]; exact hinv.hsave.1
  · rw [hr13 .x8 (by decide), hr12 .x8 (by decide), hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hx8]; unfold rdW MachineState.getMem; rw [hm1]; exact hinv.hsave.2.1
  · rw [hx9]; unfold rdW MachineState.getMem; rw [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.1
  · rw [hr13 .x18 (by decide), hr12 .x18 (by decide), hr11 .x18 (by decide), hr10 .x18 (by decide), hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide), hr4 .x18 (by decide), hx18]; unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hinv.hsave.2.2.2.1
  · rw [hr13 .x19 (by decide), hr12 .x19 (by decide), hr11 .x19 (by decide), hr10 .x19 (by decide), hr9 .x19 (by decide), hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide), hr5 .x19 (by decide), hx19]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.1
  · rw [hr13 .x20 (by decide), hr12 .x20 (by decide), hr11 .x20 (by decide), hr10 .x20 (by decide), hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide), hr6 .x20 (by decide), hx20]; unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.1
  · rw [hr13 .x21 (by decide), hr12 .x21 (by decide), hr11 .x21 (by decide), hr10 .x21 (by decide), hr9 .x21 (by decide), hr8 .x21 (by decide), hr7 .x21 (by decide), hx21]; unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.2.1
  · rw [hr13 .x22 (by decide), hr12 .x22 (by decide), hr11 .x22 (by decide), hr10 .x22 (by decide), hr9 .x22 (by decide), hr8 .x22 (by decide), hx22]; unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.2.2.1
  · rw [hr13 .x23 (by decide), hr12 .x23 (by decide), hr11 .x23 (by decide), hr10 .x23 (by decide), hr9 .x23 (by decide), hx23]; unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.2.2.2.1
  · rw [hr13 .x24 (by decide), hr12 .x24 (by decide), hr11 .x24 (by decide), hr10 .x24 (by decide), hx24]; unfold rdW MachineState.getMem; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.2.2.2.2.1
  · rw [hr13 .x25 (by decide), hr12 .x25 (by decide), hr11 .x25 (by decide), hx25]; unfold rdW MachineState.getMem; rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.2.2.2.2.2.1
  · rw [hr13 .x26 (by decide), hr12 .x26 (by decide), hx26]; unfold rdW MachineState.getMem; rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hr13 .x27 (by decide), hx27]; unfold rdW MachineState.getMem; rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hinv.hsave.2.2.2.2.2.2.2.2.2.2.2.2

-- =====================================================================
-- Section 5: Master Spec & Primal/Dual Half-ULP Error Bridges
-- =====================================================================

private theorem cellLayout64ToCholesky_spec_cs {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : CellBareissCfg} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base cellLayout64ToCholeskyCode)
    (hok : c.Ok regions image s0) (hdesc : c.DescMatches s0)
    (hbase : 0x1000 + 4 * (base + 411) < 2 ^ 64)
    (halign : retPC.toNat % 4 = 0)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC)
    (h10 : s0.getReg .x10 = BitVec.ofNat 64 c.desc_ptr) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (cellBareissCyc c.k c.L_in c.P_words c.L_D c.L_MU)
        (cellBareissCyc c.k c.L_in c.P_words c.L_D c.L_MU) ∧
      sf.pc = retPC ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf c.ModRange ∧
      (∀ i, i < c.k → getU sf (c.dOutPtr i) c.L_D =
        bareissRoundU c.P_words (cellIntVal s0 (c.detPtr (c.a + i + 1))).natAbs
          (cellIntVal s0 (c.detPtr (c.a + i))).natAbs) ∧
      (∀ i j, j < i → i < c.k →
        getS sf (c.muOutPtr i j) c.L_MU =
          bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)))
            (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs ∧
        getS sf (c.muOutPtr j i) c.L_MU =
          bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)))
            (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs) := by
  let ctx : CBCtx regions image base c s0 := ⟨hslice, hok, hdesc, hbase⟩
  obtain ⟨s1, r1, hp1, hm1, hs0, hs1, hsave⟩ := cb_prologue_save ctx hpc h10
  obtain ⟨s2, r2, hp2, hm2, hinv2⟩ := cb_prologue_load ctx hp1 hm1 hs0 hs1 hsave
  obtain ⟨s3, r3, hp3, hinv3, hD3⟩ := cb_d_loop ctx hp2 hinv2
  obtain ⟨s4, r4, hp4, hinv4, hD4, hMU4⟩ := cb_mu_loop ctx hp3 hinv3
  obtain ⟨s5, r5, hp5, hm5, hcs5⟩ := cb_epilogue ctx hp4 hinv4
  have hret_fetch : fetch image s5 = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) :=
    (cbSlice_ret hslice).fetch_eq (k := 0) (by decide) rfl (by rw [Nat.add_zero]; exact hp5)
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ :=
    step_ret_pc_ex (regions := regions) hret_fetch hp5 ((hcs5 .x1 (Or.inl rfl)).trans hra) halign
  have hrun := ((((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo r3).thenDo r4).thenDo
    (GuardedRunsLe.of_exact (r5.thenDo rret)))
  have hcyc_eq : cellBareissCyc c.k c.L_in c.P_words c.L_D c.L_MU =
      45 + c.k * (37 + 2 * digit32UnpackCyc c.L_in + divRoundSCyc c.L_in c.P_words c.L_D) +
        c.k * 5 + c.k * c.k * (65 + 8 * c.L_MU + 2 * digit32UnpackCyc c.L_in + divRoundSCyc c.L_in c.P_words c.L_MU) := by
    unfold cellBareissCyc; ring
  refine ⟨sf, hrun.mono (by omega) (by omega), hpcf,
    fun r hr => (hrf r).trans (hcs5 r hr),
    hinv4.hmem.trans (MemExcept.of_mem_eq (hmf.trans hm5) _),
    fun i hi => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm5]).trans ((hD4 i hi).trans (hD3 i hi)),
    fun i j hj hi => by
      have h1 := getS_congr (s := s4) (s' := sf) (ptr := c.muOutPtr i j) (L := c.L_MU) fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm5]
      have h2 := getS_congr (s := s4) (s' := sf) (ptr := c.muOutPtr j i) (L := c.L_MU) fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm5]
      rw [h1, h2]; exact hMU4 i j hj hi⟩

/-- **Master Relocatable Spec for `cellLayout64ToCholeskyCode` (411 instrs, `IsFullCalleeSaved`):**
Converts strided `[a, a+k)` `CellLayout64` `determinant` and `nu` radix-`2^32` arrays directly into
word-aligned fixed-point Cholesky tables `(D_out, MU_out)` with exact half-ULP rounding,
preserving **`sp` (`x2`) + all 13 `IsCalleeSaved` (`IsFullCalleeSaved`)**, returning to ANY
4-byte-aligned `retPC : BitVec 64`, and writing ONLY `c.ModRange` (`D_out ∪ MU_out ∪ scratch`)! -/
theorem cellLayout64ToCholesky_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : CellBareissCfg} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base cellLayout64ToCholeskyCode)
    (hok : c.Ok regions image s0) (hdesc : c.DescMatches s0)
    (hbase : 0x1000 + 4 * (base + 411) < 2 ^ 64)
    (halign : retPC.toNat % 4 = 0)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC)
    (h10 : s0.getReg .x10 = BitVec.ofNat 64 c.desc_ptr) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (cellBareissCyc c.k c.L_in c.P_words c.L_D c.L_MU)
        (cellBareissCyc c.k c.L_in c.P_words c.L_D c.L_MU) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf c.ModRange ∧
      (∀ i, i < c.k → getU sf (c.dOutPtr i) c.L_D =
        bareissRoundU c.P_words (cellIntVal s0 (c.detPtr (c.a + i + 1))).natAbs
          (cellIntVal s0 (c.detPtr (c.a + i))).natAbs) ∧
      (∀ i j, j < i → i < c.k →
        getS sf (c.muOutPtr i j) c.L_MU =
          bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)))
            (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs ∧
        getS sf (c.muOutPtr j i) c.L_MU =
          bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)))
            (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs) := by
  have hok_m : c.Ok regions (maskImage image base cellLayout64ToCholeskyCode.length) s0 := by
    cases hok; constructor <;> assumption
  obtain ⟨sf, hrun_m, hpcf, hcs, hmem, hD, hMU⟩ :=
    cellLayout64ToCholesky_spec_cs (sliceAt_maskImage hslice) hok_m hdesc hbase halign hpc hra h10
  obtain ⟨hrun_orig, hfull⟩ :=
    guardedRunsLe_maskImage_fullCalleeSaved hslice cellLayout64ToCholeskyCode_preservesSp hrun_m hcs
  exact ⟨sf, hrun_orig, hpcf, hfull, hmem, hD, hMU⟩

/-- **End-to-End Exact Half-ULP Error & `Compressor.Primal` / `Compressor.Dual` Bridge**
for `cellLayout64ToCholeskyCode`: proves `≤ 1 / (2 * 2^(64 * P_words))` error on ALL `D_out[i]`
and BOTH lower `MU_out[i, j]` and upper `MU_out[j, i]` slots directly from RV64IM post-state `sf`! -/
theorem cellLayout64ToCholesky_err_le {regions : MemoryRegions} {image : Image}
    {c : CellBareissCfg} {s0 sf : State}
    (hok : c.Ok regions image s0)
    (hD : ∀ i, i < c.k → getU sf (c.dOutPtr i) c.L_D =
      bareissRoundU c.P_words (cellIntVal s0 (c.detPtr (c.a + i + 1))).natAbs
        (cellIntVal s0 (c.detPtr (c.a + i))).natAbs)
    (hMU : ∀ i j, j < i → i < c.k →
      getS sf (c.muOutPtr i j) c.L_MU =
        bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)))
          (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs ∧
      getS sf (c.muOutPtr j i) c.L_MU =
        bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)))
          (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs) :
    let scale : ℝ := (2 : ℝ) ^ (64 * c.P_words)
    (∀ i, i < c.k →
      |(getU sf (c.dOutPtr i) c.L_D : ℝ) / scale -
        ((cellIntVal s0 (c.detPtr (c.a + i + 1))).natAbs : ℝ) /
        ((cellIntVal s0 (c.detPtr (c.a + i))).natAbs : ℝ)| ≤ 1 / (2 * scale)) ∧
    (∀ i j, j < i → i < c.k →
      |(getS sf (c.muOutPtr i j) c.L_MU : ℝ) / scale -
        (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)) : ℝ) /
        ((cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs : ℝ)| ≤ 1 / (2 * scale) ∧
      |(getS sf (c.muOutPtr j i) c.L_MU : ℝ) / scale -
        (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)) : ℝ) /
        ((cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs : ℝ)| ≤ 1 / (2 * scale)) := by
  dsimp only
  refine ⟨fun i hi => ?_, fun i j hj hi => ?_⟩
  · rw [hD i hi]
    have hpos := hok.hdet_pos i (by omega)
    have hpos_abs : 0 < (cellIntVal s0 (c.detPtr (c.a + i))).natAbs := by omega
    exact bareissRoundU_err_le c.P_words _ hpos_abs
  · have hpos := hok.hdet_pos (j + 1) (by omega)
    rw [show c.a + (j + 1) = c.a + j + 1 by omega] at hpos
    have hpos_abs : 0 < (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs := by omega
    have herr := bareissRoundS_err_le c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j))) hpos_abs
    rw [(hMU i j hj hi).1, (hMU i j hj hi).2]
    exact ⟨herr, herr⟩

/-- **End-to-End `Compressor.Primal` & `Compressor.Dual` Bridge for `cellLayout64ToCholeskyCode`:**
Directly discharges ALL fixed-point Cholesky error hypotheses of `Compressor.Primal`
(`hD_pos`, `hD_lo`, `hD_hi` with `ε_D = 1 / (2 * 2^P * d_min)`), `Compressor.Dual` Mode A /
`Compressor.Primal` `U_hi` (`≤ 1 / (2 * 2^P)`), and `Compressor.Dual` Mode B (`hW_err`, `hW_bnd`)
directly from the RV64IM post-state `sf` of `cellLayout64ToCholesky_spec`! -/
theorem cellLayout64ToCholesky_primal_dual_bridge {regions : MemoryRegions} {image : Image}
    {c : CellBareissCfg} {s0 sf : State}
    (hok : c.Ok regions image s0) (hP : 1 ≤ c.P_words)
    (hD : ∀ i, i < c.k → getU sf (c.dOutPtr i) c.L_D =
      bareissRoundU c.P_words (cellIntVal s0 (c.detPtr (c.a + i + 1))).natAbs
        (cellIntVal s0 (c.detPtr (c.a + i))).natAbs)
    (hMU : ∀ i j, j < i → i < c.k →
      getS sf (c.muOutPtr i j) c.L_MU =
        bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)))
          (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs ∧
      getS sf (c.muOutPtr j i) c.L_MU =
        bareissRoundS c.P_words (cellIntVal s0 (c.nuPtr (c.a + i) (c.a + j)))
          (cellIntVal s0 (c.detPtr (c.a + j + 1))).natAbs)
    (A_blk : Compressor.Primal.Square c.k) (M_rev : Compressor.Dual.Square c.k) {d_min : ℝ}
    (hd_min : 0 < d_min)
    (hA_sq : ∀ i : Fin c.k, (A_blk i i) ^ 2 =
      ((cellIntVal s0 (c.detPtr (c.a + i.val + 1))).natAbs : ℝ) /
        ((cellIntVal s0 (c.detPtr (c.a + i.val))).natAbs : ℝ))
    (hA_min : ∀ i : Fin c.k, d_min ≤ (A_blk i i) ^ 2)
    (hε_lt : 1 / (2 * (2 : ℝ) ^ (64 * c.P_words) * d_min) < 1)
    (hM_rev : ∀ i j : Fin c.k, i < j →
      M_rev i j = (cellIntVal s0 (c.nuPtr (c.a + (c.k - 1 - i.val)) (c.a + (c.k - 1 - j.val))) : ℝ) /
        ((cellIntVal s0 (c.detPtr (c.a + (c.k - 1 - j.val) + 1))).natAbs : ℝ)) :
    let scale : ℝ := (2 : ℝ) ^ (64 * c.P_words)
    let ε_D : ℝ := 1 / (2 * scale * d_min)
    (0 ≤ ε_D ∧ ε_D < 1 ∧
      (∀ i : Fin c.k, 0 < getU sf (c.dOutPtr i.val) c.L_D) ∧
      (∀ i : Fin c.k, (1 - ε_D) * (A_blk i i) ^ 2 ≤ (getU sf (c.dOutPtr i.val) c.L_D : ℝ) / scale) ∧
      (∀ i : Fin c.k, (getU sf (c.dOutPtr i.val) c.L_D : ℝ) / scale ≤ (1 + ε_D) * (A_blk i i) ^ 2)) ∧
    (∀ i j : Fin c.k, i < j →
      |(getS sf (c.muOutPtr i.val j.val) c.L_MU : ℝ) / scale -
        (cellIntVal s0 (c.nuPtr (c.a + j.val) (c.a + i.val)) : ℝ) /
        ((cellIntVal s0 (c.detPtr (c.a + i.val + 1))).natAbs : ℝ)| ≤ 1 / (2 * scale)) ∧
    ((∀ i j : Fin c.k, i < j →
      |M_rev i j - (getS sf (c.muOutPtr (c.k - 1 - j.val) (c.k - 1 - i.val)) c.L_MU : ℝ) / scale| ≤
        1 / (2 * scale)) ∧
     ((∀ i j : Fin c.k, i < j →
        2 * (cellIntVal s0 (c.nuPtr (c.a + (c.k - 1 - i.val)) (c.a + (c.k - 1 - j.val)))).natAbs ≤
          (cellIntVal s0 (c.detPtr (c.a + (c.k - 1 - j.val) + 1))).natAbs) →
      ∀ i j : Fin c.k, i < j →
        -(2 ^ (64 * c.P_words - 1) : Int) ≤ getS sf (c.muOutPtr (c.k - 1 - j.val) (c.k - 1 - i.val)) c.L_MU ∧
        getS sf (c.muOutPtr (c.k - 1 - j.val) (c.k - 1 - i.val)) c.L_MU ≤ (2 ^ (64 * c.P_words - 1) : Int))) := by
  dsimp only
  have hprimal := bareiss_to_primal_prefixSelect_hyp
    (fun r => (cellIntVal s0 (c.detPtr r)).natAbs) c.a
    (fun i => getU sf (c.dOutPtr i.val) c.L_D) A_blk hd_min
    (fun i hi => by have := hok.hdet_pos i (by omega); omega)
    hA_sq hA_min (fun i => hD i.val i.isLt) hε_lt
  have hmodeB := bareiss_to_dual_modeB_W_hyp
    (fun r => (cellIntVal s0 (c.detPtr r)).natAbs) (fun r col => cellIntVal s0 (c.nuPtr r col))
    M_rev (fun i j => getS sf (c.muOutPtr (c.k - 1 - j) (c.k - 1 - i)) c.L_MU) hP
    (fun j hj => by have := hok.hdet_pos (j + 1) (by omega); rw [← Nat.add_assoc] at this; omega)
    hM_rev (fun i j hij => (hMU (c.k - 1 - i.val) (c.k - 1 - j.val) (by omega) (by omega)).2)
  refine ⟨hprimal, fun i j hij => ?_, hmodeB⟩
  exact ((cellLayout64ToCholesky_err_le hok hD hMU).2 j.val i.val hij j.isLt).2

end Compressor.Adapters
