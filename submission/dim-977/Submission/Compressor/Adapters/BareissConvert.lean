import Submission.Compressor.Adapters.BareissConvertCore
import Submission.Compressor.Adapters.BareissCellConvert

/-!
# Relocatable RV64IM Bareiss `(D_r, ν) → (D, MU)` Converter: Master Specs & Primal/Dual Bridges

Completes `Compressor.Adapters.BareissConvertCore` and re-exports `Compressor.Adapters.BareissCellConvert`:
- `bareissToCholesky_spec` (361 instrs, `IsFullCalleeSaved`, arbitrary 4-byte-aligned `retPC`)
- `bareissToCholesky_err_le` & `bareissToCholesky_primal_dual_bridge` (exact `≤ 1/2 ULP` error +
  direct discharge of `Compressor.Primal` and `Compressor.Dual` Mode A / Mode B hypotheses!)
- `cellLayout64ToCholesky_spec` & `cellLayout64ToCholesky_err_le` (411 instrs, via `BareissCellConvert`).
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal

private theorem btc_slot1d_end_le {q k L : Nat} (hq : q < k) :
    q * L + L ≤ k * L := by
  have h := Nat.mul_le_mul_right L hq
  rwa [Nat.succ_mul] at h

private theorem btc_slot2d_end_le {r col k L : Nat} (hr : r < k) (hcol : col < k) :
    (r * k + col) * L + L ≤ k * k * L := by
  have h1 : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k hr
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 := Nat.mul_le_mul_right L (show r * k + col + 1 ≤ k * k by omega)
  rwa [Nat.add_mul, Nat.one_mul] at h2

private theorem btc_slot2d_lt_pow61 {r col k L : Nat} (hr : r < k) (hcol : col < k)
    (hk : k < 2 ^ 20) (hL : L < 2 ^ 20) : (r * k + col) * L < 2 ^ 61 := by
  have h1 : r * k + col < k * k := by
    have h := Nat.mul_le_mul_right k hr; rw [Nat.succ_mul] at h; omega
  have h2 : k * k < 2 ^ 20 * 2 ^ 20 := Nat.mul_lt_mul'' hk hk
  have h3 : (r * k + col) * L < 2 ^ 40 * 2 ^ 20 := Nat.mul_lt_mul'' (by omega) hL
  omega

private theorem btc_ret_lt {base k : Nat} (hb : 0x1000 + 4 * (base + 361) < 2 ^ 64)
    (hk : k ≤ 361) : 0x1000 + 4 * (base + k) < 2 ^ 64 := by omega

private theorem btc_getU_eq_of_rdW_eq {s1 s2 : State} {p1 p2 L : Nat}
    (h : ∀ l < L, rdW s1 (p1 + 8 * l) = rdW s2 (p2 + 8 * l)) :
    getU s1 p1 L = getU s2 p2 L := by
  induction L with
  | zero => simp only [getU_zero]
  | succ k ih =>
    rw [getU_succ, getU_succ, ih (fun l hl => h l (by omega)), h k (by omega)]

private theorem btc_getS_eq_of_rdW_eq {s1 s2 : State} {p1 p2 L : Nat}
    (h : ∀ l < L, rdW s1 (p1 + 8 * l) = rdW s2 (p2 + 8 * l)) :
    getS s1 p1 L = getS s2 p2 L := by
  unfold getS; rw [btc_getU_eq_of_rdW_eq h]

/-- Part 3a (`63..88`): compute `MU_out[i, j]` via `bareissDivRoundS`. -/
private theorem btc_mu_div_part {regions image base c s0 st i j}
    (ctx : BTCCtx regions image base c s0) (hi : i < c.k) (hj : j < i)
    (hpc : st.pc = pcAt (base + 63))
    (hx26 : st.getReg .x26 = BitVec.ofNat 64 i) (hx27 : st.getReg .x27 = BitVec.ofNat 64 j)
    (hinv : BTCInv c s0 st) :
    ∃ d1 : State,
      GuardedRunsLe regions image st d1 (31 + divRoundSCyc c.L_in c.P_words c.L_MU)
        (31 + divRoundSCyc c.L_in c.P_words c.L_MU) ∧
      d1.pc = pcAt (base + 88) ∧
      d1.getReg .x26 = BitVec.ofNat 64 i ∧ d1.getReg .x27 = BitVec.ofNat 64 j ∧
      MemExcept st d1 (fun a => InRange a (c.muOutPtr i j) (c.muOutPtr i j + 8 * c.L_MU) ∨
        InRange a c.divWorkPtr (c.divWorkPtr + 8 * divWorkWords c.L_in c.P_words)) ∧
      BTCInv c s0 d1 ∧
      getS d1 (c.muOutPtr i j) c.L_MU =
        bareissRoundS c.P_words (c.nuVal s0 (c.a + i) (c.a + j)) (c.denVal s0 (c.a + j + 1)) := by
  have hsl := btcSlice_p2 ctx.hsl
  have hd_eq := hinv.desc_eq ctx
  have hk_lt : c.k < 2 ^ 64 := by have := ctx.hok.hak; have := ctx.hok.hn_bnd; omega
  have hlt_j : (st.getReg .x27).toNat < (st.getReg .x26).toNat := by
    rw [hx27, hx26, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hpc) hpc hlt_j
  obtain ⟨a2, ra2, hpa2, hma2, hx5_2, hra2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx5_3, hra3⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx5_4, hra4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx5_5, hra5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hpa4) hpa4 (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx6_6, hra6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hpa5) hpa5 ctx.hok.hdesc (i := 9) (by decide) (by rw [hra5 .x8 (by decide), hra4 .x8 (by decide), hra3 .x8 (by decide), hra2 .x8 (by decide), hra1 .x8, hinv.hs0]; exact bv64_add_sext12_nat (off := 72) (by decide)) (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx10_7, hra7⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hpa6) hpa6 (by decide)
  obtain ⟨a8, ra8, hpa8, hma8, hx5_8, hra8⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hpa7) hpa7 (by decide)
  obtain ⟨a9, ra9, hpa9, hma9, hx6_9, hra9⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hpa8) hpa8 (by decide)
  obtain ⟨a10, ra10, hpa10, hma10, hx5_10, hra10⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hpa9) hpa9 (by decide)
  obtain ⟨a11, ra11, hpa11, hma11, hx5_11, hra11⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hpa10) hpa10 (by decide)
  obtain ⟨a12, ra12, hpa12, hma12, hx5_12, hra12⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hpa11) hpa11 (by decide)
  obtain ⟨a13, ra13, hpa13, hma13, hx5_13, hra13⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hpa12) hpa12 (by decide)
  obtain ⟨a14, ra14, hpa14, hma14, hx7_14, hra14⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hpa13) hpa13 ctx.hok.hdesc (i := 7) (by decide) (by rw [hra13 .x8 (by decide), hra12 .x8 (by decide), hra11 .x8 (by decide), hra10 .x8 (by decide), hra9 .x8 (by decide), hra8 .x8 (by decide), hra7 .x8 (by decide), hra6 .x8 (by decide), hra5 .x8 (by decide), hra4 .x8 (by decide), hra3 .x8 (by decide), hra2 .x8 (by decide), hra1 .x8, hinv.hs0]; exact bv64_add_sext12_nat (off := 56) (by decide)) (by decide)
  obtain ⟨a15, ra15, hpa15, hma15, hx11_15, hra15⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hpa14) hpa14 (by decide)
  obtain ⟨b1, rb1, hpb1, hmb1, hx5_b1, hrb1⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hpa15) hpa15 (by decide)
  obtain ⟨b2, rb2, hpb2, hmb2, hx5_b2, hrb2⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hpb1) hpb1 (by decide)
  obtain ⟨b3, rb3, hpb3, hmb3, hx5_b3, hrb3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hpb2) hpb2 (by decide)
  obtain ⟨b4, rb4, hpb4, hmb4, hx5_b4, hrb4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hpb3) hpb3 (by decide)
  obtain ⟨b5, rb5, hpb5, hmb5, hx12_b5, hrb5⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hpb4) hpb4 (by decide)
  obtain ⟨b6, rb6, hpb6, hmb6, hx13_b6, hrb6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 23) (by decide) hpb5) hpb5 (by decide)
  obtain ⟨b7, rb7, hpb7, hmb7, hx14_b7, hrb7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 24) (by decide) hpb6) hpb6 (by decide)
  obtain ⟨b8, rb8, hpb8, hmb8, hx15_b8, hrb8⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hpb7) hpb7 (by decide)
  obtain ⟨b9, rb9, hpb9, hmb9, hx16_b9, hrb9⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 26) (by decide) hpb8) hpb8 (by decide)
  obtain ⟨b10, rb10, hpb10, hmb10, hx1_b10, hrb10⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hpb9) hpb9 (btc_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm_a15 : a15.mem = st.mem := hma15.trans (hma14.trans (hma13.trans (hma12.trans (hma11.trans (hma10.trans (hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))))))))
  have hm_b10 : b10.mem = st.mem := hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hm_a15)))))))))
  have ha15_cs : ∀ r, IsCalleeSaved r → a15.getReg r = st.getReg r := fun r hr => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hra15 r hn.2.2.2.2).trans ((hra14 r hn.2.2.1).trans ((hra13 r hn.1).trans ((hra12 r hn.1).trans
      ((hra11 r hn.1).trans ((hra10 r hn.1).trans ((hra9 r hn.2.1).trans ((hra8 r hn.1).trans ((hra7 r hn.2.2.2.1).trans
        ((hra6 r hn.2.1).trans ((hra5 r hn.1).trans ((hra4 r hn.1).trans ((hra3 r hn.1).trans ((hra2 r hn.1).trans (hra1 r))))))))))))))
  have hb10_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → b10.getReg r = st.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrb10 r h1).trans ((hrb9 r hn.2.2.2.2.2).trans ((hrb8 r hn.2.2.2.2.1).trans ((hrb7 r hn.2.2.2.1).trans
      ((hrb6 r hn.2.2.1).trans ((hrb5 r hn.2.1).trans ((hrb4 r hn.1).trans ((hrb3 r hn.1).trans ((hrb2 r hn.1).trans
        ((hrb1 r hn.1).trans (ha15_cs r hr))))))))))
  have hlt_mu : (i * c.k + j) * c.L_MU < 2 ^ 61 :=
    btc_slot2d_lt_pow61 hi (by omega) (by have := ctx.hok.hak; have := ctx.hok.hn_bnd; omega)
      (by have := ctx.hok.hL_bnd; omega)
  have hlt_m : ∀ r col, r < c.n → col < c.n → (r * c.n + col) * c.L_in < 2 ^ 61 := fun r col hr hcol =>
    btc_slot2d_lt_pow61 hr hcol ctx.hok.hn_bnd (by have := ctx.hok.hL_bnd; omega)
  have ha7_cs : ∀ r, IsCalleeSaved r → a7.getReg r = st.getReg r := fun r hr => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hra7 r hn.2.2).trans ((hra6 r hn.2.1).trans ((hra5 r hn.1).trans ((hra4 r hn.1).trans ((hra3 r hn.1).trans ((hra2 r hn.1).trans (hra1 r))))))
  have ha9_6 : a9.getReg .x6 = BitVec.ofNat 64 (c.a + j) := by
    rw [hx6_9, hra8 .x19 (by decide), ha7_cs .x19 (by decide), hinv.hs3,
        hra8 .x27 (by decide), ha7_cs .x27 (by decide), hx27, bv64_add]
  have ha14_7 : a14.getReg .x7 = BitVec.ofNat 64 c.M_ptr := by
    rw [hx7_14, show rdW a13 (c.desc_ptr + 8 * 7) = rdW st (c.desc_ptr + 8 * 7) by unfold rdW MachineState.getMem; rw [hma13, hma12, hma11, hma10, hma9, hma8, hma7, hma6, hma5, hma4, hma3, hma2, hma1]]
    exact hd_eq.2.2.2.2.2.2.2.1
  have hri_n : c.a + i < c.n := by have := ctx.hok.hak; omega
  have hcj_n : c.a + j < c.n := by have := ctx.hok.hak; omega
  have hb10_10 : b10.getReg .x10 = BitVec.ofNat 64 (c.muOutPtr i j) := by
    rw [hrb10 .x10 (by decide), hrb9 .x10 (by decide), hrb8 .x10 (by decide), hrb7 .x10 (by decide),
        hrb6 .x10 (by decide), hrb5 .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide),
        hrb2 .x10 (by decide), hrb1 .x10 (by decide), hra15 .x10 (by decide), hra14 .x10 (by decide),
        hra13 .x10 (by decide), hra12 .x10 (by decide), hra11 .x10 (by decide), hra10 .x10 (by decide),
        hra9 .x10 (by decide), hra8 .x10 (by decide), hx10_7, hx6_6,
        show rdW a5 (c.desc_ptr + 8 * 9) = rdW st (c.desc_ptr + 8 * 9) by unfold rdW MachineState.getMem; rw [hma5, hma4, hma3, hma2, hma1],
        hd_eq.2.2.2.2.2.2.2.2.2.1, hra6 .x5 (by decide), hx5_5, hx5_4, hx5_3, hx5_2,
        hra1 .x26, hx26, hra1 .x20, hinv.hs4, hra2 .x27 (by decide), hra1 .x27, hx27,
        hra3 .x24 (by decide), hra2 .x24 (by decide), hra1 .x24, hinv.hs8,
        bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' hlt_mu, bv64_add]; rfl
  have hb10_11 : b10.getReg .x11 = BitVec.ofNat 64 (c.mEntryPtr (c.a + i) (c.a + j)) := by
    rw [hrb10 .x11 (by decide), hrb9 .x11 (by decide), hrb8 .x11 (by decide), hrb7 .x11 (by decide),
        hrb6 .x11 (by decide), hrb5 .x11 (by decide), hrb4 .x11 (by decide), hrb3 .x11 (by decide),
        hrb2 .x11 (by decide), hrb1 .x11 (by decide), hx11_15, ha14_7, hra14 .x5 (by decide),
        hx5_13, hx5_12, hx5_11, hx5_10, hra9 .x5 (by decide), hx5_8, ha7_cs .x19 (by decide), hinv.hs3,
        ha7_cs .x26 (by decide), hx26, hra9 .x18 (by decide), hra8 .x18 (by decide), ha7_cs .x18 (by decide), hinv.hs2,
        hra10 .x6 (by decide), ha9_6,
        hra11 .x21 (by decide), hra10 .x21 (by decide), hra9 .x21 (by decide), hra8 .x21 (by decide), ha7_cs .x21 (by decide), hinv.hs5,
        bv64_add, bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' (hlt_m (c.a + i) (c.a + j) hri_n hcj_n), bv64_add]; rfl
  have hb10_12 : b10.getReg .x12 = BitVec.ofNat 64 (c.mEntryPtr (c.a + j) (c.a + j)) := by
    have ha15_6 : a15.getReg .x6 = BitVec.ofNat 64 (c.a + j) :=
      (hra15 .x6 (by decide)).trans ((hra14 .x6 (by decide)).trans ((hra13 .x6 (by decide)).trans
        ((hra12 .x6 (by decide)).trans ((hra11 .x6 (by decide)).trans ((hra10 .x6 (by decide)).trans ha9_6)))))
    rw [hrb10 .x12 (by decide), hrb9 .x12 (by decide), hrb8 .x12 (by decide), hrb7 .x12 (by decide),
        hrb6 .x12 (by decide), hx12_b5, hrb4 .x7 (by decide), hrb3 .x7 (by decide), hrb2 .x7 (by decide),
        hrb1 .x7 (by decide), hra15 .x7 (by decide), ha14_7, hx5_b4, hx5_b3, hx5_b2, hx5_b1,
        ha15_6, ha15_cs .x18 (by decide), hinv.hs2, hrb1 .x6 (by decide), ha15_6,
        hrb2 .x21 (by decide), hrb1 .x21 (by decide), ha15_cs .x21 (by decide), hinv.hs5,
        bv64_mul_nat, bv64_add, bv64_mul_nat, slli3_eq_mul8' (hlt_m (c.a + j) (c.a + j) hcj_n hcj_n), bv64_add]; rfl
  have hnum_b10 : getS b10 (c.mEntryPtr (c.a + i) (c.a + j)) c.L_in = c.nuVal s0 (c.a + i) (c.a + j) :=
    (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_b10]).trans (hinv.m_entry_eq ctx hri_n hcj_n).2
  have hden_b10 : getU b10 (c.mEntryPtr (c.a + j) (c.a + j)) c.L_in = c.denVal s0 (c.a + j + 1) :=
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_b10]).trans (hinv.m_entry_eq ctx hcj_n hcj_n).1
  have hfit_s := ctx.hok.hfit_MU i j hj hi
  have hfit_u : bareissRoundU c.P_words (c.nuVal s0 (c.a + i) (c.a + j)).natAbs
      (c.denVal s0 (c.a + j + 1)) < 2 ^ (64 * c.L_MU) :=
    lt_of_lt_of_le hfit_s (Nat.pow_le_pow_right (by decide) (by omega))
  have hle_ij' : (i * c.k + j) * c.L_MU + c.L_MU ≤ c.k * c.k * c.L_MU :=
    btc_slot2d_end_le hi (by omega)
  have hdisj_ms_ij : c.muOutPtr i j + 8 * c.L_MU ≤ c.scratch ∨
      c.scratch + 8 * bareissConvertScratchWords c.L_in c.P_words ≤ c.muOutPtr i j := by
    dsimp only [BareissConvertCfg.muOutPtr] at *
    rcases ctx.hok.hdisj_MS with h | h <;> [left; right] <;> omega
  have hdisj_m_slot : ∀ r col, r < c.n → col < c.n →
      (c.muOutPtr i j + 8 * c.L_MU ≤ c.mEntryPtr r col ∨ c.mEntryPtr r col + 8 * c.L_in ≤ c.muOutPtr i j) ∧
      (c.divWorkPtr + 8 * divWorkWords c.L_in c.P_words ≤ c.mEntryPtr r col ∨ c.mEntryPtr r col + 8 * c.L_in ≤ c.divWorkPtr) := fun r col hr hcol => by
    have hle_m : (r * c.n + col) * c.L_in + c.L_in ≤ c.n * c.n * c.L_in :=
      btc_slot2d_end_le hr hcol
    refine ⟨by rcases ctx.hok.hdisj_MM with h | h <;> [right; left] <;> dsimp only [BareissConvertCfg.muOutPtr, BareissConvertCfg.mEntryPtr] at * <;> omega,
      by rcases ctx.hok.hdisj_MSr with h | h <;> [right; left] <;> dsimp only [BareissConvertCfg.mEntryPtr, BareissConvertCfg.divWorkPtr, bareissConvertScratchWords] at * <;> omega⟩
  obtain ⟨d1, rd1, hpd1, hfull1, hmem1, _, hneg1⟩ := bareissDivRoundS_spec (btcSlice_div ctx.hsl)
    (ctx.buf_muOut (r := i) (col := j) hi (by omega)) (ctx.buf_mEntry hri_n hcj_n) (ctx.buf_mEntry hcj_n hcj_n) ctx.buf_divWork
    (hdisj_m_slot (c.a + i) (c.a + j) hri_n hcj_n).1 (hdisj_m_slot (c.a + j) (c.a + j) hcj_n hcj_n).1
    (by dsimp only [BareissConvertCfg.divWorkPtr, bareissConvertScratchWords] at *; rcases hdisj_ms_ij with h | h <;> omega)
    (hdisj_m_slot (c.a + i) (c.a + j) hri_n hcj_n).2 (hdisj_m_slot (c.a + j) (c.a + j) hcj_n hcj_n).2
    ctx.hok.hLin_pos ctx.hok.hLMU_pos (by have := ctx.hok.hL_bnd; omega)
    (by have := ctx.hbase; unfold btcOffDiv; omega)
    (by rw [hden_b10]; have := ctx.hok.hD_pos (j + 1) (by omega); rwa [← Nat.add_assoc] at this)
    (by rw [hden_b10]; have := ctx.hok.hD_hi (j + 1) (by omega); rwa [← Nat.add_assoc] at this)
    (by rw [hnum_b10, hden_b10]; exact hfit_u)
    (pcAt_aligned4 (base + 88)) hpb10 (by rw [hx1_b10])
    hb10_10 hb10_11 hb10_12
    ((hrb10 .x13 (by decide)).trans ((hrb9 .x13 (by decide)).trans ((hrb8 .x13 (by decide)).trans ((hrb7 .x13 (by decide)).trans (hx13_b6.trans ((hrb5 .x21 (by decide)).trans ((hrb4 .x21 (by decide)).trans ((hrb3 .x21 (by decide)).trans ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans ((ha15_cs .x21 (by decide)).trans hinv.hs5)))))))))))
    ((hrb10 .x14 (by decide)).trans ((hrb9 .x14 (by decide)).trans ((hrb8 .x14 (by decide)).trans (hx14_b7.trans ((hrb6 .x22 (by decide)).trans ((hrb5 .x22 (by decide)).trans ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans ((ha15_cs .x22 (by decide)).trans hinv.hs6)))))))))))
    ((hrb10 .x15 (by decide)).trans ((hrb9 .x15 (by decide)).trans (hx15_b8.trans ((hrb7 .x24 (by decide)).trans ((hrb6 .x24 (by decide)).trans ((hrb5 .x24 (by decide)).trans ((hrb4 .x24 (by decide)).trans ((hrb3 .x24 (by decide)).trans ((hrb2 .x24 (by decide)).trans ((hrb1 .x24 (by decide)).trans ((ha15_cs .x24 (by decide)).trans hinv.hs8)))))))))))
    ((hrb10 .x16 (by decide)).trans (hx16_b9.trans ((hrb8 .x25 (by decide)).trans ((hrb7 .x25 (by decide)).trans ((hrb6 .x25 (by decide)).trans ((hrb5 .x25 (by decide)).trans ((hrb4 .x25 (by decide)).trans ((hrb3 .x25 (by decide)).trans ((hrb2 .x25 (by decide)).trans ((hrb1 .x25 (by decide)).trans ((ha15_cs .x25 (by decide)).trans hinv.hs9)))))))))))
  have hmem_step : MemExcept st d1 (fun a => InRange a (c.muOutPtr i j) (c.muOutPtr i j + 8 * c.L_MU) ∨
      InRange a c.divWorkPtr (c.divWorkPtr + 8 * divWorkWords c.L_in c.P_words)) :=
    (MemExcept.of_mem_eq hm_b10 _).trans hmem1
  have hmem_mod : MemExcept st d1 c.ModRange := hmem_step.mono fun a ha => by
    rcases ha with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · right; left; dsimp only [InRange, BareissConvertCfg.muOutPtr] at *; omega
    · right; right; dsimp only [InRange, BareissConvertCfg.divWorkPtr, bareissConvertScratchWords] at *; omega
  have hinv_d1 : BTCInv c s0 d1 := hinv.preserve
    (fun r hr h1 _ _ => (hfull1 r (Or.inr hr)).trans (hb10_cs r hr h1))
    (fun q hq => hmem_step.rdW_eq (by have := ctx.hok.hscratch.lt_pow64; dsimp only [bareissConvertScratchWords, divWorkWords] at *; omega) (by
      rintro (⟨p1, p2⟩ | ⟨p1, p2⟩)
      · dsimp only [bareissConvertScratchWords, divWorkWords] at *; rcases hdisj_ms_ij with h | h <;> omega
      · unfold BareissConvertCfg.divWorkPtr at p1; omega))
    (fun l hl => hmem_step.rdW_eq (by have := ctx.buf_oneBuf.lt_pow64; dsimp only [BareissConvertCfg.oneBufPtr] at *; omega) (by
      rintro (⟨p1, p2⟩ | ⟨p1, p2⟩)
      · dsimp only [BareissConvertCfg.oneBufPtr, bareissConvertScratchWords, divWorkWords] at *; rcases hdisj_ms_ij with h | h <;> omega
      · unfold BareissConvertCfg.oneBufPtr BareissConvertCfg.divWorkPtr at *; omega))
    hmem_mod
  have r_a := (((((((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13).thenDo ra14).thenDo ra15
  have r_b := ((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10
  exact ⟨d1, ((GuardedRunsLe.of_exact (r_a.thenDo r_b)).thenDo rd1).mono (by omega) (by omega),
    hpd1, (hfull1 .x26 (by decide)).trans ((hb10_cs .x26 (by decide) (by decide)).trans hx26),
    (hfull1 .x27 (by decide)).trans ((hb10_cs .x27 (by decide) (by decide)).trans hx27),
    hmem_step, hinv_d1, by rw [hneg1 (by rw [hnum_b10, hden_b10]; exact hfit_s), hnum_b10, hden_b10]⟩

/-- Part 3b (`88..103`): mirror `MU_out[j, i] := MU_out[i, j]` via `biCopyCode`, increment `j`, loop. -/
private theorem btc_mu_mirror_part {regions image base c s0 d1 i j}
    (ctx : BTCCtx regions image base c s0) (hi : i < c.k) (hj : j < i)
    (hpc : d1.pc = pcAt (base + 88))
    (hx26 : d1.getReg .x26 = BitVec.ofNat 64 i) (hx27 : d1.getReg .x27 = BitVec.ofNat 64 j)
    (hinv : BTCInv c s0 d1) :
    ∃ d2 : State,
      GuardedRunsLe regions image d1 d2 (23 + 8 * c.L_MU) (23 + 8 * c.L_MU) ∧
      d2.pc = pcAt (base + 63) ∧
      d2.getReg .x26 = BitVec.ofNat 64 i ∧ d2.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      MemOnlyIn d1 d2 (c.muOutPtr j i) (c.muOutPtr j i + 8 * c.L_MU) ∧
      BTCInv c s0 d2 ∧
      getS d2 (c.muOutPtr j i) c.L_MU = getS d1 (c.muOutPtr i j) c.L_MU ∧
      getS d2 (c.muOutPtr i j) c.L_MU = getS d1 (c.muOutPtr i j) c.L_MU := by
  have hsl := btcSlice_p2 ctx.hsl
  have hd_eq := hinv.desc_eq ctx
  obtain ⟨e1, re1, hpe1, hme1, hx5_1, hre1⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 28) (by decide) hpc) hpc (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx5_2, hre2⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 29) (by decide) hpe1) hpe1 (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx5_3, hre3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 30) (by decide) hpe2) hpe2 (by decide)
  obtain ⟨e4, re4, hpe4, hme4, hx5_4, hre4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 31) (by decide) hpe3) hpe3 (by decide)
  obtain ⟨e5, re5, hpe5, hme5, hx6_5, hre5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 32) (by decide) hpe4) hpe4 ctx.hok.hdesc (i := 9) (by decide) (by rw [hre4 .x8 (by decide), hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hinv.hs0]; exact bv64_add_sext12_nat (off := 72) (by decide)) (by decide)
  obtain ⟨e6, re6, hpe6, hme6, hx10_6, hre6⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 33) (by decide) hpe5) hpe5 (by decide)
  obtain ⟨e7, re7, hpe7, hme7, hx5_7, hre7⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 34) (by decide) hpe6) hpe6 (by decide)
  obtain ⟨e8, re8, hpe8, hme8, hx5_8, hre8⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 35) (by decide) hpe7) hpe7 (by decide)
  obtain ⟨e9, re9, hpe9, hme9, hx5_9, hre9⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 36) (by decide) hpe8) hpe8 (by decide)
  obtain ⟨e10, re10, hpe10, hme10, hx5_10, hre10⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 37) (by decide) hpe9) hpe9 (by decide)
  obtain ⟨e11, re11, hpe11, hme11, hx11_11, hre11⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 38) (by decide) hpe10) hpe10 (by decide)
  obtain ⟨e12, re12, hpe12, hme12, hx12_12, hre12⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 39) (by decide) hpe11) hpe11 (by decide)
  obtain ⟨e13, re13, hpe13, hme13, hx1_13, hre13⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 40) (by decide) hpe12) hpe12 (btc_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm_e13 : e13.mem = d1.mem := hme13.trans (hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))))
  have he13_cs : ∀ r, IsCalleeSaved r → r ≠ .x1 → e13.getReg r = d1.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hre13 r h1).trans ((hre12 r hn.2.2.2.2).trans ((hre11 r hn.2.2.2.1).trans ((hre10 r hn.1).trans
      ((hre9 r hn.1).trans ((hre8 r hn.1).trans ((hre7 r hn.1).trans ((hre6 r hn.2.2.1).trans
        ((hre5 r hn.2.1).trans ((hre4 r hn.1).trans ((hre3 r hn.1).trans ((hre2 r hn.1).trans (hre1 r hn.1))))))))))))
  have hlt_mu_idx : ∀ r col, r < c.k → col < c.k → (r * c.k + col) * c.L_MU < 2 ^ 61 := fun r col hr hcol =>
    btc_slot2d_lt_pow61 hr hcol (by have := ctx.hok.hak; have := ctx.hok.hn_bnd; omega)
      (by have := ctx.hok.hL_bnd; omega)
  have hx6_v : e5.getReg .x6 = BitVec.ofNat 64 c.MU_out := by
    rw [hx6_5, show rdW e4 (c.desc_ptr + 8 * 9) = rdW d1 (c.desc_ptr + 8 * 9) by unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1]]
    exact hd_eq.2.2.2.2.2.2.2.2.2.1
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
    btc_slot_disj hi (by omega) (Or.inl (by omega))
  have hret101 : 0x1000 + 4 * (base + 101) < 2 ^ 64 := btc_ret_lt ctx.hbase (by decide)
  obtain ⟨cp, rcp, hpcp, hntcp, hmcp, hvalcp⟩ := biCopy_spec (ret := base + 101) (btcSlice_copy ctx.hsl)
    (ctx.buf_muOut (r := j) (col := i) (by omega) hi) (ctx.buf_muOut (r := i) (col := j) hi (by omega)).toRead
    (Or.inr hdisj_ij) (by have := ctx.hok.hL_bnd; omega) hret101 hpe13
    (by rw [hx1_13]) he13_10 he13_11 he13_12
  have hcp_27 : cp.getReg .x27 = BitVec.ofNat 64 j :=
    (hntcp .x27 (by decide)).trans ((he13_cs .x27 (by decide) (by decide)).trans hx27)
  obtain ⟨f1, rf1, hpf1, hmf1, hx27_1, hrf1⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 41) (by decide) hpcp) hpcp (by decide) hcp_27 (by decide)
  obtain ⟨f2, rf2, hpf2, hmf2, hrf2⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 42) (by decide) hpf1) hpf1 (btc_pcAt_jl base (by omega) (by decide) (by decide))
  have hmem_only : MemOnlyIn d1 f2 (c.muOutPtr j i) (c.muOutPtr j i + 8 * c.L_MU) :=
    ((MemOnlyIn.of_mem_eq hm_e13 _ _).trans hmcp).trans (MemOnlyIn.of_mem_eq (hmf2.trans hmf1) _ _)
  have hle_ji : (j * c.k + i) * c.L_MU + c.L_MU ≤ c.k * c.k * c.L_MU :=
    btc_slot2d_end_le (by omega) hi
  have hdisj_ms_ji : c.muOutPtr j i + 8 * c.L_MU ≤ c.scratch ∨
      c.scratch + 8 * bareissConvertScratchWords c.L_in c.P_words ≤ c.muOutPtr j i := by
    dsimp only [BareissConvertCfg.muOutPtr] at *
    rcases ctx.hok.hdisj_MS with h | h <;> [left; right] <;> omega
  have hinv_f2 : BTCInv c s0 f2 := hinv.preserve
    (fun r hr h1 _ h27 => (hrf2 r).trans ((hrf1 r h27).trans ((hntcp r (isNotTemp_of_isFullCalleeSaved (Or.inr hr))).trans (he13_cs r hr h1))))
    (fun q hq => hmem_only.rdW_eq (by have := ctx.hok.hscratch.lt_pow64; dsimp only [bareissConvertScratchWords, divWorkWords] at *; omega)
      (by dsimp only [bareissConvertScratchWords, divWorkWords] at *; rcases hdisj_ms_ji with h | h <;> omega))
    (fun l hl => hmem_only.rdW_eq (by have := ctx.buf_oneBuf.lt_pow64; dsimp only [BareissConvertCfg.oneBufPtr] at *; omega)
      (by dsimp only [BareissConvertCfg.oneBufPtr, bareissConvertScratchWords, divWorkWords] at *; rcases hdisj_ms_ji with h | h <;> omega))
    (MemExcept.of_memOnlyIn hmem_only fun _ h1 h2 => Or.inr (Or.inl ⟨by dsimp only [BareissConvertCfg.muOutPtr] at *; omega, by
      dsimp only [BareissConvertCfg.muOutPtr] at *; omega⟩))
  have hgs_ji : getS f2 (c.muOutPtr j i) c.L_MU = getS d1 (c.muOutPtr i j) c.L_MU := by
    apply btc_getS_eq_of_rdW_eq; intro l hl
    calc rdW f2 (c.muOutPtr j i + 8 * l) = rdW cp (c.muOutPtr j i + 8 * l) := by unfold rdW MachineState.getMem; rw [hmf2, hmf1]
      _ = rdW e13 (c.muOutPtr i j + 8 * l) := hvalcp l hl
      _ = rdW d1 (c.muOutPtr i j + 8 * l) := by unfold rdW MachineState.getMem; rw [hm_e13]
  have hgs_ij : getS f2 (c.muOutPtr i j) c.L_MU = getS d1 (c.muOutPtr i j) c.L_MU :=
    getS_congr fun l hl => hmem_only.rdW_eq (by have := (ctx.buf_muOut (r := i) (col := j) hi (by omega)).lt_pow64; dsimp only [BareissConvertCfg.muOutPtr] at *; omega)
      (by rcases hdisj_ij with h | h <;> omega)
  have r_pre := (((((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11).thenDo re12).thenDo re13
  exact ⟨f2, (((GuardedRunsLe.of_exact r_pre).thenDo rcp).thenDo (GuardedRunsLe.of_exact (rf1.thenDo rf2))).mono (by omega) (by omega),
    hpf2, (hrf2 .x26).trans ((hrf1 .x26 (by decide)).trans ((hntcp .x26 (by decide)).trans ((he13_cs .x26 (by decide) (by decide)).trans hx26))),
    (hrf2 .x27).trans hx27_1, hmem_only, hinv_f2, hgs_ji, hgs_ij⟩

/-- Part 3 (`60..105`): nested `MU_out` loop writing BOTH lower `(i, j)` and upper `(j, i)` triangles
without disturbing `D_out`! -/
private theorem btc_mu_loop {regions image base c s0 s3}
    (ctx : BTCCtx regions image base c s0) (hpc : s3.pc = pcAt (base + 60)) (hinv : BTCInv c s0 s3) :
    ∃ s4 : State,
      GuardedRunsLe regions image s3 s4
        (2 + c.k * 5 + c.k * c.k * (54 + 8 * c.L_MU + divRoundSCyc c.L_in c.P_words c.L_MU))
        (2 + c.k * 5 + c.k * c.k * (54 + 8 * c.L_MU + divRoundSCyc c.L_in c.P_words c.L_MU)) ∧
      s4.pc = pcAt (base + 105) ∧ BTCInv c s0 s4 ∧
      (∀ i, i < c.k → getU s4 (c.dOutPtr i) c.L_D = getU s3 (c.dOutPtr i) c.L_D) ∧
      (∀ i j, j < i → i < c.k →
        getS s4 (c.muOutPtr i j) c.L_MU =
          bareissRoundS c.P_words (c.nuVal s0 (c.a + i) (c.a + j)) (c.denVal s0 (c.a + j + 1)) ∧
        getS s4 (c.muOutPtr j i) c.L_MU =
          bareissRoundS c.P_words (c.nuVal s0 (c.a + i) (c.a + j)) (c.denVal s0 (c.a + j + 1))) := by
  have hsl := btcSlice_p2 ctx.hsl
  set innerCyc := 54 + 8 * c.L_MU + divRoundSCyc c.L_in c.P_words c.L_MU
  obtain ⟨u0, r0, hp0, hm0, hx26_0, hr0⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc) hpc (by decide)
  rw [sext12_zero] at hx26_0
  have hinv0 : BTCInv c s0 u0 := hinv.preserve (fun r _ _ h26 _ => hr0 r h26)
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm0])
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm0]) (MemExcept.of_mem_eq hm0 _)
  let OutInv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 61) ∧ st.getReg .x26 = BitVec.ofNat 64 i ∧ BTCInv c s0 st ∧
    (∀ q, q < c.k → getU st (c.dOutPtr q) c.L_D = getU s3 (c.dOutPtr q) c.L_D) ∧
    (∀ r col, col < r → r < i →
      getS st (c.muOutPtr r col) c.L_MU =
        bareissRoundS c.P_words (c.nuVal s0 (c.a + r) (c.a + col)) (c.denVal s0 (c.a + col + 1)) ∧
      getS st (c.muOutPtr col r) c.L_MU =
        bareissRoundS c.P_words (c.nuVal s0 (c.a + r) (c.a + col)) (c.denVal s0 (c.a + col + 1)))
  have h0 : OutInv 0 u0 := ⟨hp0, hx26_0, hinv0,
    fun _ _ => getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm0],
    fun _ _ _ hr => absurd hr (Nat.not_lt_zero _)⟩
  have hstep_out : ∀ i st, i < c.k → OutInv i st →
      ∃ b4, GuardedRunsLe regions image st b4 (5 + c.k * innerCyc) (5 + c.k * innerCyc) ∧
        True ∧ OutInv (i + 1) b4 := fun i st hi ⟨hp, hx, hin, hDp, hMUp⟩ => by
        have hk_lt : c.k < 2 ^ 64 := by have := ctx.hok.hak; have := ctx.hok.hn_bnd; omega
        have hlt_i : (st.getReg .x26).toNat < (st.getReg .x20).toNat := by
          rw [hx, hin.hs4, bv64_toNat_eq (by omega), bv64_toNat_eq hk_lt]; exact hi
        obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp) hp hlt_i
        obtain ⟨a2, ra2, hpa2, hma2, hx27_0, hra2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hpa1) hpa1 (by decide)
        rw [sext12_zero] at hx27_0
        have hm_a2 : a2.mem = st.mem := hma2.trans hma1
        have hinv_a2 : BTCInv c s0 a2 := hin.preserve (fun r _ _ _ h27 => (hra2 r h27).trans (hra1 r))
          (fun _ _ => by unfold rdW MachineState.getMem; rw [hm_a2])
          (fun _ _ => by unfold rdW MachineState.getMem; rw [hm_a2]) (MemExcept.of_mem_eq hm_a2 _)
        let InInv : Nat → State → Prop := fun j t =>
          t.pc = pcAt (base + 63) ∧ t.getReg .x26 = BitVec.ofNat 64 i ∧ t.getReg .x27 = BitVec.ofNat 64 j ∧
          BTCInv c s0 t ∧
          (∀ q, q < c.k → getU t (c.dOutPtr q) c.L_D = getU s3 (c.dOutPtr q) c.L_D) ∧
          (∀ r col, col < r → (r < i ∨ (r = i ∧ col < j)) →
            getS t (c.muOutPtr r col) c.L_MU =
              bareissRoundS c.P_words (c.nuVal s0 (c.a + r) (c.a + col)) (c.denVal s0 (c.a + col + 1)) ∧
            getS t (c.muOutPtr col r) c.L_MU =
              bareissRoundS c.P_words (c.nuVal s0 (c.a + r) (c.a + col)) (c.denVal s0 (c.a + col + 1)))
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
              obtain ⟨t2, rt2, hpt2, hx26_2, hx27_2, hmt2, hint2, hval2⟩ :=
                btc_mu_div_part ctx hi hj hpt hx26t hx27t hint
              obtain ⟨t3, rt3, hpt3, hx26_3, hx27_3, hmt3, hint3, hji3, hij3⟩ :=
                btc_mu_mirror_part ctx hi hj hpt2 hx26_2 hx27_2 hint2
              have hD_pres : ∀ q, q < c.k → getU t3 (c.dOutPtr q) c.L_D = getU s3 (c.dOutPtr q) c.L_D := fun q hq => by
                have hle_q : q * c.L_D + c.L_D ≤ c.k * c.L_D := btc_slot1d_end_le hq
                have hdisj_dm : c.dOutPtr q + 8 * c.L_D ≤ c.MU_out ∨ c.MU_out + 8 * (c.k * c.k * c.L_MU) ≤ c.dOutPtr q := by
                  dsimp only [BareissConvertCfg.dOutPtr] at *
                  rcases ctx.hok.hdisj_DM with h | h <;> [left; right] <;> omega
                have hdisj_ds : c.dOutPtr q + 8 * c.L_D ≤ c.scratch ∨ c.scratch + 8 * bareissConvertScratchWords c.L_in c.P_words ≤ c.dOutPtr q := by
                  dsimp only [BareissConvertCfg.dOutPtr] at *
                  rcases ctx.hok.hdisj_DS with h | h <;> [left; right] <;> omega
                have hle_ij : (i * c.k + j) * c.L_MU + c.L_MU ≤ c.k * c.k * c.L_MU := btc_slot2d_end_le hi (by omega)
                have hle_ji : (j * c.k + i) * c.L_MU + c.L_MU ≤ c.k * c.k * c.L_MU := btc_slot2d_end_le (by omega) hi
                have hcon := getU_congr (s := t) (s' := t3) (ptr := c.dOutPtr q) (L := c.L_D) fun l hl => by
                  have hlt64 : c.dOutPtr q + 8 * l < 2 ^ 64 := by have := (ctx.buf_dOut (i := q) hq).lt_pow64; dsimp only [BareissConvertCfg.dOutPtr] at *; omega
                  have e3 := hmt3.rdW_eq hlt64 (by dsimp only [BareissConvertCfg.muOutPtr] at *; rcases hdisj_dm with h | h <;> omega)
                  have e2 := hmt2.rdW_eq hlt64 (by
                    rintro (⟨p1, p2⟩ | ⟨p1, p2⟩)
                    · dsimp only [BareissConvertCfg.muOutPtr] at *; rcases hdisj_dm with h | h <;> omega
                    · dsimp only [BareissConvertCfg.divWorkPtr, bareissConvertScratchWords] at *; rcases hdisj_ds with h | h <;> omega)
                  exact e3.trans e2
                exact hcon.trans (hDt q hq)
              have hMU_pres : ∀ r col, col < r → (r < i ∨ (r = i ∧ col < j + 1)) →
                  getS t3 (c.muOutPtr r col) c.L_MU =
                    bareissRoundS c.P_words (c.nuVal s0 (c.a + r) (c.a + col)) (c.denVal s0 (c.a + col + 1)) ∧
                  getS t3 (c.muOutPtr col r) c.L_MU =
                    bareissRoundS c.P_words (c.nuVal s0 (c.a + r) (c.a + col)) (c.denVal s0 (c.a + col + 1)) := fun r col hcr hrc => by
                by_cases hcur : r = i ∧ col = j
                · rcases hcur with ⟨rfl, rfl⟩
                  exact ⟨hij3.trans hval2, hji3.trans hval2⟩
                · have hold : r < i ∨ (r = i ∧ col < j) := by omega
                  have hrk : r < c.k := by omega
                  have hck : col < c.k := by omega
                  have hpres_slot : ∀ p q, p < c.k → q < c.k → (p ≠ i ∨ q ≠ j) → (p ≠ j ∨ q ≠ i) →
                      getS t3 (c.muOutPtr p q) c.L_MU = getS t (c.muOutPtr p q) c.L_MU := fun p q hp' hq' hne1 hne2 => by
                    have hdisj1 := btc_slot_disj (muBase := c.MU_out) (L := c.L_MU) hq' (by omega : j < c.k) hne1
                    have hdisj2 := btc_slot_disj (muBase := c.MU_out) (L := c.L_MU) hq' hi hne2
                    have hle_pq : (p * c.k + q) * c.L_MU + c.L_MU ≤ c.k * c.k * c.L_MU := btc_slot2d_end_le hp' hq'
                    have hdisj_s : c.muOutPtr p q + 8 * c.L_MU ≤ c.scratch ∨
                        c.scratch + 8 * bareissConvertScratchWords c.L_in c.P_words ≤ c.muOutPtr p q := by
                      dsimp only [BareissConvertCfg.muOutPtr] at *
                      rcases ctx.hok.hdisj_MS with h | h <;> [left; right] <;> omega
                    exact getS_congr fun l hl => by
                      have hlt64 : c.muOutPtr p q + 8 * l < 2 ^ 64 := by have := (ctx.buf_muOut (r := p) (col := q) hp' hq').lt_pow64; dsimp only [BareissConvertCfg.muOutPtr] at *; omega
                      have e3 := hmt3.rdW_eq hlt64 (by dsimp only [BareissConvertCfg.muOutPtr] at *; rcases hdisj2 with h | h <;> omega)
                      have e2 := hmt2.rdW_eq hlt64 (by
                        rintro (⟨p1, p2⟩ | ⟨p1, p2⟩)
                        · dsimp only [BareissConvertCfg.muOutPtr] at *; rcases hdisj1 with h | h <;> omega
                        · dsimp only [BareissConvertCfg.divWorkPtr, bareissConvertScratchWords] at *; rcases hdisj_s with h | h <;> omega)
                      exact e3.trans e2
                  have hne_rc_ij : r ≠ i ∨ col ≠ j := by by_cases h : r = i <;> [right; left] <;> omega
                  have hne_rc_ji : r ≠ j ∨ col ≠ i := by right; omega
                  have hne_cr_ij : col ≠ i ∨ r ≠ j := by left; omega
                  have hne_cr_ji : col ≠ j ∨ r ≠ i := by by_cases h : r = i <;> [left; right] <;> omega
                  rw [hpres_slot r col hrk hck hne_rc_ij hne_rc_ji, hpres_slot col r hck hrk hne_cr_ij hne_cr_ji]
                  exact hMUt r col hcr hold
              exact ⟨t3, (rt2.thenDo rt3).mono (by omega) (by omega), trivial, hpt3, hx26_3, hx27_3, hint3, hD_pres, hMU_pres⟩
        obtain ⟨b1, rin, _, hpb1, hx26_b1, hx27_b1, hinv_b1, hD_b1, hMU_b1⟩ :=
          GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) i hstep_in hin0
        have hge_j : (b1.getReg .x26).toNat ≤ (b1.getReg .x27).toNat := by rw [hx26_b1, hx27_b1]
        obtain ⟨b2, rb2, hpb2, hmb2, hrb2⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hpb1) hpb1 hge_j (btc_pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨b3, rb3, hpb3, hmb3, hx26_b3, hrb3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 43) (by decide) hpb2) hpb2 (by decide) ((hrb2 .x26).trans hx26_b1) (by decide)
        obtain ⟨b4, rb4, hpb4, hmb4, hrb4⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 44) (by decide) hpb3) hpb3 (btc_pcAt_jl base (by omega) (by decide) (by decide))
        have hm_b4 : b4.mem = b1.mem := hmb4.trans (hmb3.trans hmb2)
        have hinv_b4 : BTCInv c s0 b4 := hinv_b1.preserve (fun r _ _ h26 _ => (hrb4 r).trans ((hrb3 r h26).trans (hrb2 r)))
          (fun _ _ => by unfold rdW MachineState.getMem; rw [hm_b4])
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
  obtain ⟨u2, rex, hp2, hm2, hr2⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 hge_i (btc_pcAt_br base (by omega) (by decide) (by decide))
  have hinv2 : BTCInv c s0 u2 := hinv1.preserve (fun r _ _ _ _ => hr2 r)
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm2])
    (fun _ _ => by unfold rdW MachineState.getMem; rw [hm2]) (MemExcept.of_mem_eq hm2 _)
  have hcyc_eq : c.k * (5 + c.k * innerCyc) = c.k * 5 + c.k * c.k * innerCyc := by ring
  refine ⟨u2, (((GuardedRunsLe.of_exact r0).thenDo rloop).thenDo (GuardedRunsLe.of_exact rex)).mono (by omega) (by omega),
    hp2, hinv2,
    fun i hi => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm2]).trans (hD1 i hi),
    fun i j hj hi => by
      have h1 := getS_congr (s := u1) (s' := u2) (ptr := c.muOutPtr i j) (L := c.L_MU) fun _ _ => by unfold rdW MachineState.getMem; rw [hm2]
      have h2 := getS_congr (s := u1) (s' := u2) (ptr := c.muOutPtr j i) (L := c.L_MU) fun _ _ => by unfold rdW MachineState.getMem; rw [hm2]
      rw [h1, h2]; exact hMU1 i j hj hi⟩

/-- Part 4 (`105..118`, 13 steps): restore `ra, s0, s2..s11`, and `s1` LAST from `scratch[0..12]`. -/
private theorem btc_epilogue {regions image base c s0 s4}
    (ctx : BTCCtx regions image base c s0) (hpc : s4.pc = pcAt (base + 105)) (hinv : BTCInv c s0 s4) :
    ∃ s5 : State, GuardedRuns regions image s4 s5 13 13 ∧
      s5.pc = pcAt (base + 118) ∧ s5.mem = s4.mem ∧
      ∀ r, IsCalleeSaved r → s5.getReg r = s0.getReg r := by
  have hsl := btcSlice_p2 ctx.hsl
  have hld_addr : ∀ (q : Nat) (hq : q < 13),
      BitVec.ofNat 64 c.scratch + signExtend12 (BitVec.ofNat 12 (8 * q)) =
        BitVec.ofNat 64 (c.scratch + 8 * q) := fun q hq => bv64_add_sext12_nat (by omega)
  have hs_n : 13 ≤ bareissConvertScratchWords c.L_in c.P_words := by unfold bareissConvertScratchWords; omega
  obtain ⟨u1, r1, hp1, hm1, hx1, hr1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 45) (by decide) hpc) hpc ctx.hok.hscratch.toRead (i := 0) (by omega) (by rw [hinv.hs1]; exact hld_addr 0 (by decide)) (by decide)
  obtain ⟨u2, r2, hp2, hm2, hx8, hr2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 46) (by decide) hp1) hp1 ctx.hok.hscratch.toRead (i := 1) (by omega) (by rw [hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 1 (by decide)) (by decide)
  obtain ⟨u3, r3, hp3, hm3, hx18, hr3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 47) (by decide) hp2) hp2 ctx.hok.hscratch.toRead (i := 3) (by omega) (by rw [hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 3 (by decide)) (by decide)
  obtain ⟨u4, r4, hp4, hm4, hx19, hr4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 48) (by decide) hp3) hp3 ctx.hok.hscratch.toRead (i := 4) (by omega) (by rw [hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 4 (by decide)) (by decide)
  obtain ⟨u5, r5, hp5, hm5, hx20, hr5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 49) (by decide) hp4) hp4 ctx.hok.hscratch.toRead (i := 5) (by omega) (by rw [hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 5 (by decide)) (by decide)
  obtain ⟨u6, r6, hp6, hm6, hx21, hr6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 50) (by decide) hp5) hp5 ctx.hok.hscratch.toRead (i := 6) (by omega) (by rw [hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 6 (by decide)) (by decide)
  obtain ⟨u7, r7, hp7, hm7, hx22, hr7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 51) (by decide) hp6) hp6 ctx.hok.hscratch.toRead (i := 7) (by omega) (by rw [hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 7 (by decide)) (by decide)
  obtain ⟨u8, r8, hp8, hm8, hx23, hr8⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 52) (by decide) hp7) hp7 ctx.hok.hscratch.toRead (i := 8) (by omega) (by rw [hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 8 (by decide)) (by decide)
  obtain ⟨u9, r9, hp9, hm9, hx24, hr9⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 53) (by decide) hp8) hp8 ctx.hok.hscratch.toRead (i := 9) (by omega) (by rw [hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 9 (by decide)) (by decide)
  obtain ⟨u10, r10, hp10, hm10, hx25, hr10⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 54) (by decide) hp9) hp9 ctx.hok.hscratch.toRead (i := 10) (by omega) (by rw [hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 10 (by decide)) (by decide)
  obtain ⟨u11, r11, hp11, hm11, hx26, hr11⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 55) (by decide) hp10) hp10 ctx.hok.hscratch.toRead (i := 11) (by omega) (by rw [hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 11 (by decide)) (by decide)
  obtain ⟨u12, r12, hp12, hm12, hx27, hr12⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 56) (by decide) hp11) hp11 ctx.hok.hscratch.toRead (i := 12) (by omega) (by rw [hr11 .x9 (by decide), hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 12 (by decide)) (by decide)
  obtain ⟨u13, r13, hp13, hm13, hx9, hr13⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 57) (by decide) hp12) hp12 ctx.hok.hscratch.toRead (i := 2) (by omega) (by rw [hr12 .x9 (by decide), hr11 .x9 (by decide), hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9 (by decide), hinv.hs1]; exact hld_addr 2 (by decide)) (by decide)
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
-- Section 5: Master Spec & End-to-End Primal/Dual Error Bridges
-- =====================================================================

private theorem bareissToCholesky_spec_cs {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : BareissConvertCfg} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base bareissToCholeskyCode)
    (hok : c.Ok regions image s0) (hdesc : c.DescMatches s0)
    (hbase : 0x1000 + 4 * (base + 361) < 2 ^ 64)
    (halign : retPC.toNat % 4 = 0)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC)
    (h10 : s0.getReg .x10 = BitVec.ofNat 64 c.desc_ptr) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (bareissConvertCyc c.k c.L_in c.P_words c.L_D c.L_MU)
        (bareissConvertCyc c.k c.L_in c.P_words c.L_D c.L_MU) ∧
      sf.pc = retPC ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf c.ModRange ∧
      (∀ i, i < c.k → getU sf (c.dOutPtr i) c.L_D =
        bareissRoundU c.P_words (c.denVal s0 (c.a + i + 1)) (c.denVal s0 (c.a + i))) ∧
      (∀ i j, j < i → i < c.k →
        getS sf (c.muOutPtr i j) c.L_MU =
          bareissRoundS c.P_words (c.nuVal s0 (c.a + i) (c.a + j)) (c.denVal s0 (c.a + j + 1)) ∧
        getS sf (c.muOutPtr j i) c.L_MU =
          bareissRoundS c.P_words (c.nuVal s0 (c.a + i) (c.a + j)) (c.denVal s0 (c.a + j + 1))) := by
  let ctx : BTCCtx regions image base c s0 := ⟨hslice, hok, hdesc, hbase⟩
  obtain ⟨s1, r1, hp1, hm1, hs0, hs1, hsave⟩ := btc_prologue_save ctx hpc h10
  obtain ⟨s2, r2, hp2, hinv2⟩ := btc_prologue_init ctx hp1 hm1 hs0 hs1 hsave
  obtain ⟨s3, r3, hp3, hinv3, hD3⟩ := btc_d_loop ctx hp2 hinv2
  obtain ⟨s4, r4, hp4, hinv4, hD4, hMU4⟩ := btc_mu_loop ctx hp3 hinv3
  obtain ⟨s5, r5, hp5, hm5, hcs5⟩ := btc_epilogue ctx hp4 hinv4
  have hret_fetch : fetch image s5 = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) :=
    (btcSlice_ret hslice).fetch_eq (k := 0) (by decide) rfl (by rw [Nat.add_zero]; exact hp5)
  obtain ⟨sf, rret, hpcf, hmf, hrf⟩ :=
    step_ret_pc_ex (regions := regions) hret_fetch hp5 ((hcs5 .x1 (Or.inl rfl)).trans hra) halign
  have hrun := ((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo r3).thenDo r4).thenDo
    (GuardedRunsLe.of_exact (r5.thenDo rret))
  have hcyc_eq : bareissConvertCyc c.k c.L_in c.P_words c.L_D c.L_MU =
      55 + 6 * c.L_in + c.k * (34 + divRoundSCyc c.L_in c.P_words c.L_D) +
        c.k * 5 + c.k * c.k * (54 + 8 * c.L_MU + divRoundSCyc c.L_in c.P_words c.L_MU) := by
    unfold bareissConvertCyc; ring
  refine ⟨sf, hrun.mono (by omega) (by omega), hpcf,
    fun r hr => (hrf r).trans (hcs5 r hr),
    hinv4.hmem.trans (MemExcept.of_mem_eq (hmf.trans hm5) _),
    fun i hi => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm5]).trans ((hD4 i hi).trans (hD3 i hi)),
    fun i j hj hi => by
      have h1 := getS_congr (s := s4) (s' := sf) (ptr := c.muOutPtr i j) (L := c.L_MU) fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm5]
      have h2 := getS_congr (s := s4) (s' := sf) (ptr := c.muOutPtr j i) (L := c.L_MU) fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm5]
      rw [h1, h2]; exact hMU4 i j hj hi⟩

/-- **Master Relocatable Spec for `bareissToCholeskyCode` (361 instrs, `IsFullCalleeSaved`):**
Converts strided `[a, a+k)` Bareiss minors `(D_r, ν)` into word-aligned fixed-point Cholesky
tables `(D_out, MU_out)` with exact half-ULP rounding, preserving **`sp` (`x2`) + all 13
`IsCalleeSaved` (`IsFullCalleeSaved`)**, returning to ANY 4-byte-aligned `retPC : BitVec 64`,
and writing ONLY `c.ModRange` (`D_out ∪ MU_out ∪ scratch`)! -/
theorem bareissToCholesky_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : BareissConvertCfg} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base bareissToCholeskyCode)
    (hok : c.Ok regions image s0) (hdesc : c.DescMatches s0)
    (hbase : 0x1000 + 4 * (base + 361) < 2 ^ 64)
    (halign : retPC.toNat % 4 = 0)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC)
    (h10 : s0.getReg .x10 = BitVec.ofNat 64 c.desc_ptr) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (bareissConvertCyc c.k c.L_in c.P_words c.L_D c.L_MU)
        (bareissConvertCyc c.k c.L_in c.P_words c.L_D c.L_MU) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf c.ModRange ∧
      (∀ i, i < c.k → getU sf (c.dOutPtr i) c.L_D =
        bareissRoundU c.P_words (c.denVal s0 (c.a + i + 1)) (c.denVal s0 (c.a + i))) ∧
      (∀ i j, j < i → i < c.k →
        getS sf (c.muOutPtr i j) c.L_MU =
          bareissRoundS c.P_words (c.nuVal s0 (c.a + i) (c.a + j)) (c.denVal s0 (c.a + j + 1)) ∧
        getS sf (c.muOutPtr j i) c.L_MU =
          bareissRoundS c.P_words (c.nuVal s0 (c.a + i) (c.a + j)) (c.denVal s0 (c.a + j + 1))) := by
  have hok_m : c.Ok regions (maskImage image base bareissToCholeskyCode.length) s0 := by
    cases hok; constructor <;> assumption
  obtain ⟨sf, hrun_m, hpcf, hcs, hmem, hD, hMU⟩ :=
    bareissToCholesky_spec_cs (sliceAt_maskImage hslice) hok_m hdesc hbase halign hpc hra h10
  obtain ⟨hrun_orig, hfull⟩ :=
    guardedRunsLe_maskImage_fullCalleeSaved hslice bareissToCholeskyCode_preservesSp hrun_m hcs
  exact ⟨sf, hrun_orig, hpcf, hfull, hmem, hD, hMU⟩

/-- **Exact Half-ULP Error Bounds for `bareissToCholeskyCode`:**
Proves `|D_out[i] / 2^P - D_{a+i+1}/D_{a+i}| ≤ 1 / (2 * 2^P)` and
`|MU_out[i, j] / 2^P - ν_{a+i, a+j}/D_{a+j+1}| ≤ 1 / (2 * 2^P)` (for BOTH lower and mirrored
upper triangles!) directly from the RV64IM post-state `sf`. -/
theorem bareissToCholesky_err_le {regions : MemoryRegions} {image : Image}
    {c : BareissConvertCfg} {s0 sf : State}
    (hok : c.Ok regions image s0)
    (hD : ∀ i, i < c.k → getU sf (c.dOutPtr i) c.L_D =
      bareissRoundU c.P_words (c.denVal s0 (c.a + i + 1)) (c.denVal s0 (c.a + i)))
    (hMU : ∀ i j, j < i → i < c.k →
      getS sf (c.muOutPtr i j) c.L_MU =
        bareissRoundS c.P_words (c.nuVal s0 (c.a + i) (c.a + j)) (c.denVal s0 (c.a + j + 1)) ∧
      getS sf (c.muOutPtr j i) c.L_MU =
        bareissRoundS c.P_words (c.nuVal s0 (c.a + i) (c.a + j)) (c.denVal s0 (c.a + j + 1))) :
    let scale : ℝ := (2 : ℝ) ^ (64 * c.P_words)
    (∀ i, i < c.k →
      |(getU sf (c.dOutPtr i) c.L_D : ℝ) / scale -
        (c.denVal s0 (c.a + i + 1) : ℝ) / (c.denVal s0 (c.a + i) : ℝ)| ≤ 1 / (2 * scale)) ∧
    (∀ i j, j < i → i < c.k →
      |(getS sf (c.muOutPtr i j) c.L_MU : ℝ) / scale -
        (c.nuVal s0 (c.a + i) (c.a + j) : ℝ) / (c.denVal s0 (c.a + j + 1) : ℝ)| ≤ 1 / (2 * scale) ∧
      |(getS sf (c.muOutPtr j i) c.L_MU : ℝ) / scale -
        (c.nuVal s0 (c.a + i) (c.a + j) : ℝ) / (c.denVal s0 (c.a + j + 1) : ℝ)| ≤ 1 / (2 * scale)) := by
  dsimp only
  refine ⟨fun i hi => ?_, fun i j hj hi => ?_⟩
  · rw [hD i hi]
    exact bareissRoundU_err_le c.P_words _ (hok.hD_pos i (by omega))
  · have hpos := hok.hD_pos (j + 1) (by omega)
    rw [show c.a + (j + 1) = c.a + j + 1 by omega] at hpos
    have herr := bareissRoundS_err_le c.P_words (c.nuVal s0 (c.a + i) (c.a + j)) hpos
    rw [(hMU i j hj hi).1, (hMU i j hj hi).2]
    exact ⟨herr, herr⟩

/-- **End-to-End `Compressor.Primal` & `Compressor.Dual` Bridge for `bareissToCholeskyCode`:**
Directly discharges ALL fixed-point Cholesky error hypotheses of:
1. `Compressor.Primal.primal_rv64_prefix_select_contract` (`hD_pos`, `hD_lo`, `hD_hi` with
   `ε_D = 1 / (2 * 2^P * d_min)`),
2. `Compressor.Dual` Mode A / `Compressor.Primal` `U_hi` entrywise `≤ 1 / (2 * 2^P)` error
   (reading the mirrored upper triangle `MU_out[i, j]` for `i < j`!), and
3. `Compressor.Dual.modeB_rv64_wtu_and_scale_spec` (`hW_err` with `ε_μ = 1 / (2 * 2^P)` and
   `hW_bnd` for size-reduced `|μ| ≤ 1/2`),
directly from the RV64IM post-state `sf` of `bareissToCholesky_spec`! -/
theorem bareissToCholesky_primal_dual_bridge {regions : MemoryRegions} {image : Image}
    {c : BareissConvertCfg} {s0 sf : State}
    (hok : c.Ok regions image s0) (hP : 1 ≤ c.P_words)
    (hD : ∀ i, i < c.k → getU sf (c.dOutPtr i) c.L_D =
      bareissRoundU c.P_words (c.denVal s0 (c.a + i + 1)) (c.denVal s0 (c.a + i)))
    (hMU : ∀ i j, j < i → i < c.k →
      getS sf (c.muOutPtr i j) c.L_MU =
        bareissRoundS c.P_words (c.nuVal s0 (c.a + i) (c.a + j)) (c.denVal s0 (c.a + j + 1)) ∧
      getS sf (c.muOutPtr j i) c.L_MU =
        bareissRoundS c.P_words (c.nuVal s0 (c.a + i) (c.a + j)) (c.denVal s0 (c.a + j + 1)))
    (A_blk : Compressor.Primal.Square c.k) (M_rev : Compressor.Dual.Square c.k) {d_min : ℝ}
    (hd_min : 0 < d_min)
    (hA_sq : ∀ i : Fin c.k, (A_blk i i) ^ 2 = (c.denVal s0 (c.a + i.val + 1) : ℝ) / (c.denVal s0 (c.a + i.val) : ℝ))
    (hA_min : ∀ i : Fin c.k, d_min ≤ (A_blk i i) ^ 2)
    (hε_lt : 1 / (2 * (2 : ℝ) ^ (64 * c.P_words) * d_min) < 1)
    (hM_rev : ∀ i j : Fin c.k, i < j →
      M_rev i j = (c.nuVal s0 (c.a + (c.k - 1 - i.val)) (c.a + (c.k - 1 - j.val)) : ℝ) /
        (c.denVal s0 (c.a + (c.k - 1 - j.val) + 1) : ℝ)) :
    let scale : ℝ := (2 : ℝ) ^ (64 * c.P_words)
    let ε_D : ℝ := 1 / (2 * scale * d_min)
    -- (1) Primal `prefixSelect` / `diagIsqrt` hypotheses:
    (0 ≤ ε_D ∧ ε_D < 1 ∧
      (∀ i : Fin c.k, 0 < getU sf (c.dOutPtr i.val) c.L_D) ∧
      (∀ i : Fin c.k, (1 - ε_D) * (A_blk i i) ^ 2 ≤ (getU sf (c.dOutPtr i.val) c.L_D : ℝ) / scale) ∧
      (∀ i : Fin c.k, (getU sf (c.dOutPtr i.val) c.L_D : ℝ) / scale ≤ (1 + ε_D) * (A_blk i i) ^ 2)) ∧
    -- (2) Primal `U_hi` / Dual Mode A upper-triangular `≤ 1/2 ULP` error:
    (∀ i j : Fin c.k, i < j →
      |(getS sf (c.muOutPtr i.val j.val) c.L_MU : ℝ) / scale -
        (c.nuVal s0 (c.a + j.val) (c.a + i.val) : ℝ) / (c.denVal s0 (c.a + i.val + 1) : ℝ)| ≤
        1 / (2 * scale)) ∧
    -- (3) Dual Mode B `W_fp[i, j] = MU_out[k-1-j, k-1-i]` `hW_err` & size-reduced `hW_bnd`:
    ((∀ i j : Fin c.k, i < j →
      |M_rev i j - (getS sf (c.muOutPtr (c.k - 1 - j.val) (c.k - 1 - i.val)) c.L_MU : ℝ) / scale| ≤
        1 / (2 * scale)) ∧
     ((∀ i j : Fin c.k, i < j →
        2 * (c.nuVal s0 (c.a + (c.k - 1 - i.val)) (c.a + (c.k - 1 - j.val))).natAbs ≤
          c.denVal s0 (c.a + (c.k - 1 - j.val) + 1)) →
      ∀ i j : Fin c.k, i < j →
        -(2 ^ (64 * c.P_words - 1) : Int) ≤ getS sf (c.muOutPtr (c.k - 1 - j.val) (c.k - 1 - i.val)) c.L_MU ∧
        getS sf (c.muOutPtr (c.k - 1 - j.val) (c.k - 1 - i.val)) c.L_MU ≤ (2 ^ (64 * c.P_words - 1) : Int))) := by
  dsimp only
  have hprimal := bareiss_to_primal_prefixSelect_hyp (fun r => c.denVal s0 r) c.a
    (fun i => getU sf (c.dOutPtr i.val) c.L_D) A_blk hd_min
    (fun i hi => hok.hD_pos i (by omega)) hA_sq hA_min (fun i => hD i.val i.isLt) hε_lt
  have hmodeB := bareiss_to_dual_modeB_W_hyp (fun r => c.denVal s0 r) (fun r col => c.nuVal s0 r col)
    M_rev (fun i j => getS sf (c.muOutPtr (c.k - 1 - j) (c.k - 1 - i)) c.L_MU) hP
    (fun j hj => by have := hok.hD_pos (j + 1) (by omega); rwa [← Nat.add_assoc] at this)
    hM_rev (fun i j hij => (hMU (c.k - 1 - i.val) (c.k - 1 - j.val) (by omega) (by omega)).2)
  refine ⟨hprimal, fun i j hij => ?_, hmodeB⟩
  have herr := (bareissToCholesky_err_le hok hD hMU).2 j.val i.val hij j.isLt
  exact herr.2

end Compressor.Adapters
