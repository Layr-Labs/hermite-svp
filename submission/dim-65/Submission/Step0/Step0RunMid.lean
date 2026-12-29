import Submission.Step0.Step0RunEpi

/-!
# Step 0 Driver Mid-Level Helpers (`Step0RunMid`)
Proves `step0Run_chk_drop` (`L_chk_drop` [79..89]) and `step0Run_j0_branch` (`j = 0` check [64..78])
for `step0RunCode`. Zero `sorry`, `native_decide`, bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

def s0rCyJ (cyStep : Nat → Nat) (q : Nat) : Nat := cyStep q + 2 * 10 ^ 18 + 700000
def s0rCyRem (cyStep : Nat → Nat) (rem : Nat) : Nat := ∑ r ∈ Finset.range rem, s0rCyJ cyStep (r + 1)
def s0rCyM (cyStep : Nat → Nat) (m : Nat) : Nat := s0rCyRem cyStep m + 1200000
def s0rCyOut (cyStep : Nat → Nat) (m : Nat) : Nat := ∑ i ∈ Finset.range m, s0rCyM cyStep (i + 1)

theorem s0rCyOut_mono (cyStep : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    s0rCyOut cyStep a ≤ s0rCyOut cyStep b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem s0rCyM_le_out (cyStep : Nat → Nat) {m : Nat} (hm : 1 ≤ m) :
    s0rCyM cyStep m ≤ s0rCyOut cyStep m := by
  have heq : s0rCyOut cyStep m = s0rCyOut cyStep (m - 1) + s0rCyM cyStep m := by
    unfold s0rCyOut; conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ, show m - 1 + 1 = m by omega]
  omega

theorem s0rCyJ_le_rem (cyStep : Nat → Nat) {m : Nat} (hm : 1 ≤ m) :
    s0rCyJ cyStep m ≤ s0rCyRem cyStep m := by
  have heq : s0rCyRem cyStep m = s0rCyRem cyStep (m - 1) + s0rCyJ cyStep m := by
    unfold s0rCyRem; conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ, show m - 1 + 1 = m by omega]
  omega

/-- Helper (`L_chk_drop` [79..89]): runs `fpPrefixDrop(sb, m, j)` when `j + 1 < m`,
restarting `L_outer` on drop (`hDropCont`) or advancing `j += 1` (`hNextCont`). -/
theorem step0Run_chk_drop {regions : MemoryRegions} {image : Image}
    {myBase sb outPtr k ret m j d : Nat} {cyStep : Nat → Nat} {R : Step0RunBases}
    {OuterInv : Nat → State → Prop} {WinPred : State → Prop} {HandoffPred : Nat → State → Prop}
    {s0 sK : State}
    (hslice : SliceAt image myBase (step0RunCode myBase R))
    (hR : R.SlicesOk image) (hmy : myBase + 130 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk65 : k ≤ 65) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (hjm : j < m) (hrem_eq : m - j = d + 1)
    (C : Step0RunCalls regions image R sb k OuterInv WinPred HandoffPred cyStep)
    (hra : s0.getReg .x1 = pcAt ret)
    (hpK : sK.pc = pcAt (myBase + 86))
    (h18K : sK.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK))
    (h19K : sK.getReg .x19 = BitVec.ofNat 64 sb)
    (h20K : sK.getReg .x20 = BitVec.ofNat 64 k)
    (h22K : sK.getReg .x22 = BitVec.ofNat 64 outPtr)
    (h23K : sK.getReg .x23 = BitVec.ofNat 64 m)
    (h24K : sK.getReg .x24 = BitVec.ofNat 64 j)
    (hsaveK : ∀ i < 9, rdW sK (sb + OFF_S0_STK + 584 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                   | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25)
    (hcsK : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
      r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → sK.getReg r = s0.getReg r)
    (hDpK : ∀ i < m, 0 < getU sK (dEntryAddr sb i) 14)
    (hltK : j + 1 < m →
      let S_pref := ∑ i ∈ Finset.range (j + 1), log2Fp32 (getU sK (dEntryAddr sb i) 14)
      let S_full := ∑ i ∈ Finset.range m, log2Fp32 (getU sK (dEntryAddr sb i) 14)
      (m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full → OuterInv (j + 1) sK) ∧
      (¬(m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full) → C.JInv m (j + 1) sK))
    (heqK : j + 1 = m → C.JInv m (j + 1) sK)
    (hDropCont : j + 1 < m → ∀ u2 : State,
      u2.pc = pcAt (myBase + 21) →
      u2.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) →
      u2.getReg .x19 = BitVec.ofNat 64 sb → u2.getReg .x20 = BitVec.ofNat 64 k →
      u2.getReg .x22 = BitVec.ofNat 64 outPtr → u2.getReg .x23 = BitVec.ofNat 64 (j + 1) →
      (∀ i < 9, rdW u2 (sb + OFF_S0_STK + 584 + 8 * i) =
        match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                     | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                     | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25) →
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
        r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → u2.getReg r = s0.getReg r) →
      OuterInv (j + 1) u2 →
      ∃ sf : State, GuardedRunsLe regions image u2 sf (s0rCyOut cyStep (j + 1)) (s0rCyOut cyStep (j + 1)) ∧
        sf.pc = pcAt ret ∧ MemExcept u2 sf (Step0RunMod sb outPtr k) ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
        Step0RunPost sb outPtr k WinPred HandoffPred sf)
    (hNextCont : ∀ n2 : State,
      n2.pc = pcAt (myBase + 41) →
      n2.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) →
      n2.getReg .x19 = BitVec.ofNat 64 sb → n2.getReg .x20 = BitVec.ofNat 64 k →
      n2.getReg .x22 = BitVec.ofNat 64 outPtr → n2.getReg .x23 = BitVec.ofNat 64 m →
      n2.getReg .x24 = BitVec.ofNat 64 (j + 1) →
      (∀ i < 9, rdW n2 (sb + OFF_S0_STK + 584 + 8 * i) =
        match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                     | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                     | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25) →
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
        r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → n2.getReg r = s0.getReg r) →
      C.JInv m (j + 1) n2 →
      ∃ sf : State, GuardedRunsLe regions image n2 sf (s0rCyRem cyStep d + s0rCyOut cyStep (m - 1) + 1150000) (s0rCyRem cyStep d + s0rCyOut cyStep (m - 1) + 1150000) ∧
        sf.pc = pcAt ret ∧ MemExcept n2 sf (Step0RunMod sb outPtr k) ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
        Step0RunPost sb outPtr k WinPred HandoffPred sf) :
    ∃ sf : State, GuardedRunsLe regions image sK sf (s0rCyRem cyStep d + s0rCyOut cyStep (m - 1) + 1210000) (s0rCyRem cyStep d + s0rCyOut cyStep (m - 1) + 1210000) ∧
      sf.pc = pcAt ret ∧
      MemExcept sK sf (Step0RunMod sb outPtr k) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      Step0RunPost sb outPtr k WinPred HandoffPred sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 130, t < (step0RunCode myBase R).length := fun t ht => by rw [step0RunCode_length]; exact ht
  obtain ⟨k0, rk0, hpk0, hmk0, h5_k0, hrk0⟩ := step_addi_nat_ex (regions := regions) (off := 1)
    (fetch_of_slice hslice (k := 86) (hfl 86 (by decide)) hpK) hpK (by decide) h24K (by decide)
  -- Helper: from L_j_next (95) -> j += 1 -> JAL 41 -> hNextCont
  have hgo_next : ∀ sN : State, sN.pc = pcAt (myBase + 95) →
      sN.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) →
      sN.getReg .x19 = BitVec.ofNat 64 sb → sN.getReg .x20 = BitVec.ofNat 64 k →
      sN.getReg .x22 = BitVec.ofNat 64 outPtr → sN.getReg .x23 = BitVec.ofNat 64 m →
      sN.getReg .x24 = BitVec.ofNat 64 j →
      (∀ i < 9, rdW sN (sb + OFF_S0_STK + 584 + 8 * i) =
        match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                     | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                     | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25) →
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
        r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → sN.getReg r = s0.getReg r) →
      C.JInv m (j + 1) sN →
      ∃ sf : State, GuardedRunsLe regions image sN sf (s0rCyRem cyStep d + s0rCyOut cyStep (m - 1) + 1150005) (s0rCyRem cyStep d + s0rCyOut cyStep (m - 1) + 1150005) ∧
        sf.pc = pcAt ret ∧ MemExcept sN sf (Step0RunMod sb outPtr k) ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
        Step0RunPost sb outPtr k WinPred HandoffPred sf := by
    intro sN hpN h18N h19N h20N h22N h23N h24N hsaveN hcsN hInvN
    obtain ⟨n1, rn1, hpn1, hmn1, h24_n1, hrn1⟩ := step_addi_nat_ex (regions := regions) (off := 1)
      (fetch_of_slice hslice (k := 95) (hfl 95 (by decide)) hpN) hpN (by decide) h24N (by decide)
    obtain ⟨n2, rn2, hpn2, hmn2, hrn2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 96) (hfl 96 (by decide)) hpn1) hpn1
      (s8m_pcAt_jl myBase (fromIdx := 96) (toIdx := 41) (by decide) (by decide))
    have hmn2_N : n2.mem = sN.mem := hmn2.trans hmn1
    obtain ⟨sf, rN, hpcf, hmN, hcsf, hpost⟩ := hNextCont n2 hpn2
      ((hrn2 .x18).trans ((hrn1 .x18 (by decide)).trans h18N))
      ((hrn2 .x19).trans ((hrn1 .x19 (by decide)).trans h19N))
      ((hrn2 .x20).trans ((hrn1 .x20 (by decide)).trans h20N))
      ((hrn2 .x22).trans ((hrn1 .x22 (by decide)).trans h22N))
      ((hrn2 .x23).trans ((hrn1 .x23 (by decide)).trans h23N))
      ((hrn2 .x24).trans h24_n1)
      (fun i hi => by unfold rdW MachineState.getMem; rw [hmn2_N]; exact hsaveN i hi)
      (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hrn2 r).trans ((hrn1 r h24).trans (hcsN r hr h1 h18 h19 h20 h21 h22 h23 h24 h25)))
      (C.hJ_mem m (j + 1) sN n2 hmn2_N.symm hInvN)
    refine ⟨sf, ((GuardedRunsLe.of_exact (rn1.thenDo rn2)).thenDo rN).mono (by omega) (by omega), hpcf,
      fun ad had hn => by rw [hmN.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hmn2_N], hcsf, hpost⟩
  by_cases hjlt : j + 1 < m
  · obtain ⟨k1, rk1, hpk1, hmk1, hrk1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 87) (hfl 87 (by decide)) hpk0) hpk0
      (by rw [h5_k0, hrk0 .x23 (by decide), h23K, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hjlt)
    obtain ⟨k2, rk2, hpk2, hmk2, hx10_2, hrk2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 88) (hfl 88 (by decide)) hpk1) hpk1 (by decide)
    obtain ⟨k3, rk3, hpk3, hmk3, hx11_3, hrk3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 89) (hfl 89 (by decide)) hpk2) hpk2 (by decide)
    obtain ⟨k4, rk4, hpk4, hmk4, hx12_4, hrk4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 90) (hfl 90 (by decide)) hpk3) hpk3 (by decide)
    obtain ⟨k5, rk5, hpk5, hmk5, hx1_5, hrk5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 91) (hfl 91 (by decide)) hpk4) hpk4
      (pcAt_jl_small (by omega) (by have := hR.hbPrefDrop; omega)) (by decide)
    have hmk5_K : k5.mem = sK.mem := hmk5.trans (hmk4.trans (hmk3.trans (hmk2.trans (hmk1.trans hmk0))))
    have hcs_k5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → k5.getReg r = sK.getReg r := fun r hr h1 _ =>
      (hrk5 r h1).trans ((hrk4 r (s0r_cs_ne hr).2.2.2.2.2.1).trans ((hrk3 r (s0r_cs_ne hr).2.2.2.2.1).trans
        ((hrk2 r (s0r_cs_ne hr).2.2.2.1).trans ((hrk1 r).trans (hrk0 r (s0r_cs_ne hr).1)))))
    obtain ⟨sP, rP, hpP, hmP, hcsP, h10P⟩ := fpPrefixDrop_spec (m := m) (j := j) (ret := myBase + 92) hR.hPrefDrop hR.hLog2 hR.hbPrefDrop hR.hbLog2
      mem (by omega) hjm (fun i hi => (getU_congr (s := k5) (s' := sK) fun _ _ => by unfold rdW MachineState.getMem; rw [hmk5_K]).symm ▸ hDpK i hi)
      (ret_lt_pow64_of_small (by omega)) hpk5 hx1_5
      (by rw [hrk5 .x10 (by decide), hrk4 .x10 (by decide), hrk3 .x10 (by decide), hx10_2, hrk1 .x19, hrk0 .x19 (by decide), h19K])
      (by rw [hrk5 .x11 (by decide), hrk4 .x11 (by decide), hx11_3, hrk2 .x23 (by decide), hrk1 .x23, hrk0 .x23 (by decide), h23K])
      (by rw [hrk5 .x12 (by decide), hx12_4, hrk3 .x24 (by decide), hrk2 .x24 (by decide), hrk1 .x24, hrk0 .x24 (by decide), h24K])
    have hcsP' : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → sP.getReg r = sK.getReg r := fun r hr h1 h25 => (hcsP r hr).trans (hcs_k5 r hr h1 h25)
    have hmem_sP_sK : MemExcept sK sP (fun a => InRange a (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 576)) := fun ad had hn => by
      rw [hmP.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hmk5_K]
    have hsave_sP : ∀ i < 9, rdW sP (sb + OFF_S0_STK + 584 + 8 * i) =
        match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                     | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                     | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25 := fun i hi => by
      rw [hmem_sP_sK.rdW_eq (by unfold OFF_S0_STK REGION_AB_BYTES at *; omega) (by unfold InRange OFF_S0_STK; omega)]; exact hsaveK i hi
    have hD_k5 : ∀ i < m, getU k5 (dEntryAddr sb i) 14 = getU sK (dEntryAddr sb i) 14 := fun i _ =>
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmk5_K]
    have hSp_eq : (∑ i ∈ Finset.range (j + 1), log2Fp32 (getU k5 (dEntryAddr sb i) 14)) =
        ∑ i ∈ Finset.range (j + 1), log2Fp32 (getU sK (dEntryAddr sb i) 14) :=
      Finset.sum_congr rfl fun i hi => by rw [hD_k5 i (by have := Finset.mem_range.mp hi; omega)]
    have hSf_eq : (∑ i ∈ Finset.range m, log2Fp32 (getU k5 (dEntryAddr sb i) 14)) =
        ∑ i ∈ Finset.range m, log2Fp32 (getU sK (dEntryAddr sb i) 14) :=
      Finset.sum_congr rfl fun i hi => by rw [hD_k5 i (Finset.mem_range.mp hi)]
    rw [hSp_eq, hSf_eq] at h10P
    set S_pref := ∑ i ∈ Finset.range (j + 1), log2Fp32 (getU sK (dEntryAddr sb i) 14)
    set S_full := ∑ i ∈ Finset.range m, log2Fp32 (getU sK (dEntryAddr sb i) 14)
    have rpreP := (((((rk0.thenDo rk1).thenDo rk2).thenDo rk3).thenDo rk4).thenDo rk5)
    by_cases hdrop : m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full
    · rw [if_pos hdrop] at h10P
      obtain ⟨u0, ru0, hpu0, hmu0, hru0⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 92) (hfl 92 (by decide)) hpP) hpP
        (by rw [h10P, getReg_x0]; decide)
      obtain ⟨u1, ru1, hpu1, hmu1, h23_u1, hru1⟩ := step_addi_nat_ex (regions := regions) (off := 1)
        (fetch_of_slice hslice (k := 93) (hfl 93 (by decide)) hpu0) hpu0 (by decide)
        ((hru0 .x24).trans ((hcsP' .x24 (by decide) (by decide) (by decide)).trans h24K)) (by decide)
      obtain ⟨u2, ru2, hpu2, hmu2, hru2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 94) (hfl 94 (by decide)) hpu1) hpu1
        (s8m_pcAt_jl myBase (fromIdx := 94) (toIdx := 21) (by decide) (by decide))
      have hmu2_P : u2.mem = sP.mem := hmu2.trans (hmu1.trans hmu0)
      obtain ⟨sf, rO', hpcf, hmO', hcsf, hpost⟩ := hDropCont hjlt u2 hpu2
        ((hru2 .x18).trans ((hru1 .x18 (by decide)).trans ((hru0 .x18).trans ((hcsP' .x18 (by decide) (by decide) (by decide)).trans h18K))))
        ((hru2 .x19).trans ((hru1 .x19 (by decide)).trans ((hru0 .x19).trans ((hcsP' .x19 (by decide) (by decide) (by decide)).trans h19K))))
        ((hru2 .x20).trans ((hru1 .x20 (by decide)).trans ((hru0 .x20).trans ((hcsP' .x20 (by decide) (by decide) (by decide)).trans h20K))))
        ((hru2 .x22).trans ((hru1 .x22 (by decide)).trans ((hru0 .x22).trans ((hcsP' .x22 (by decide) (by decide) (by decide)).trans h22K))))
        ((hru2 .x23).trans h23_u1)
        (fun i hi => by unfold rdW MachineState.getMem; rw [hmu2_P]; exact hsave_sP i hi)
        (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hru2 r).trans ((hru1 r h23).trans ((hru0 r).trans ((hcsP' r hr h1 h25).trans (hcsK r hr h1 h18 h19 h20 h21 h22 h23 h24 h25)))))
        (C.hO_mem (j + 1) sP u2 hmu2_P.symm (C.hO_pref (j + 1) sK sP hmem_sP_sK ((hltK hjlt).1 hdrop)))
      have hcy_drop : s0rCyOut cyStep (j + 1) ≤ s0rCyOut cyStep (m - 1) := s0rCyOut_mono cyStep (by omega)
      refine ⟨sf, ((((GuardedRunsLe.of_exact rpreP).thenDo rP).thenDo (GuardedRunsLe.of_exact ((ru0.thenDo ru1).thenDo ru2))).thenDo rO').mono (by omega) (by omega),
        hpcf,
        fun ad had hn => by
          rw [hmO'.rdW_eq had hn]; have : rdW u2 ad = rdW sP ad := by unfold rdW MachineState.getMem; rw [hmu2_P]
          rw [this, hmem_sP_sK.rdW_eq had (fun h => hn (Or.inl (by unfold InRange OFF_S0_STK at h; unfold InRange REGION_AB_BYTES; omega)))],
        hcsf, hpost⟩
    · rw [if_neg hdrop] at h10P
      obtain ⟨u0, ru0, hpu0, hmu0, hru0⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 92) (hfl 92 (by decide)) hpP) hpP
        (by rw [h10P, getReg_x0]) (s8m_pcAt_br myBase (fromIdx := 92) (toIdx := 95) (by decide) (by decide))
      obtain ⟨sf, rN, hpcf, hmN, hcsf, hpost⟩ := hgo_next u0 hpu0
        ((hru0 .x18).trans ((hcsP' .x18 (by decide) (by decide) (by decide)).trans h18K))
        ((hru0 .x19).trans ((hcsP' .x19 (by decide) (by decide) (by decide)).trans h19K))
        ((hru0 .x20).trans ((hcsP' .x20 (by decide) (by decide) (by decide)).trans h20K))
        ((hru0 .x22).trans ((hcsP' .x22 (by decide) (by decide) (by decide)).trans h22K))
        ((hru0 .x23).trans ((hcsP' .x23 (by decide) (by decide) (by decide)).trans h23K))
        ((hru0 .x24).trans ((hcsP' .x24 (by decide) (by decide) (by decide)).trans h24K))
        (fun i hi => by unfold rdW MachineState.getMem; rw [hmu0]; exact hsave_sP i hi)
        (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hru0 r).trans ((hcsP' r hr h1 h25).trans (hcsK r hr h1 h18 h19 h20 h21 h22 h23 h24 h25)))
        (C.hJ_mem m (j + 1) sP u0 hmu0.symm (C.hJ_pref m (j + 1) sK sP hmem_sP_sK ((hltK hjlt).2 hdrop)))
      refine ⟨sf, ((((GuardedRunsLe.of_exact rpreP).thenDo rP).thenDo (GuardedRunsLe.of_exact ru0)).thenDo rN).mono (by omega) (by omega),
        hpcf,
        fun ad had hn => by
          rw [hmN.rdW_eq had hn]; have : rdW u0 ad = rdW sP ad := by unfold rdW MachineState.getMem; rw [hmu0]
          rw [this, hmem_sP_sK.rdW_eq had (fun h => hn (Or.inl (by unfold InRange OFF_S0_STK at h; unfold InRange REGION_AB_BYTES; omega)))],
        hcsf, hpost⟩
  · have hj_eq : j + 1 = m := by omega
    obtain ⟨k1, rk1, hpk1, hmk1, hrk1⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 87) (hfl 87 (by decide)) hpk0) hpk0
      (by rw [h5_k0, hrk0 .x23 (by decide), h23K, hj_eq]) (s8m_pcAt_br myBase (fromIdx := 87) (toIdx := 95) (by decide) (by decide))
    have hmk1_K : k1.mem = sK.mem := hmk1.trans hmk0
    obtain ⟨sf, rN, hpcf, hmN, hcsf, hpost⟩ := hgo_next k1 hpk1
      ((hrk1 .x18).trans ((hrk0 .x18 (by decide)).trans h18K))
      ((hrk1 .x19).trans ((hrk0 .x19 (by decide)).trans h19K))
      ((hrk1 .x20).trans ((hrk0 .x20 (by decide)).trans h20K))
      ((hrk1 .x22).trans ((hrk0 .x22 (by decide)).trans h22K))
      ((hrk1 .x23).trans ((hrk0 .x23 (by decide)).trans h23K))
      ((hrk1 .x24).trans ((hrk0 .x24 (by decide)).trans h24K))
      (fun i hi => by unfold rdW MachineState.getMem; rw [hmk1_K]; exact hsaveK i hi)
      (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hrk1 r).trans ((hrk0 r (s0r_cs_ne hr).1).trans (hcsK r hr h1 h18 h19 h20 h21 h22 h23 h24 h25)))
      (C.hJ_mem m (j + 1) sK k1 hmk1_K.symm (heqK hj_eq))
    refine ⟨sf, ((GuardedRunsLe.of_exact (rk0.thenDo rk1)).thenDo rN).mono (by omega) (by omega), hpcf,
      fun ad had hn => by rw [hmN.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hmk1_K], hcsf, hpost⟩

/-- Helper (`j = 0` check [64..78]): calls `biCertTSq`, compares 128-bit `D[0][6..7] ≤ T_sq`,
jumping to `L_win` (108) on early HSVP victory or continuing at `L_chk_drop` (79). -/
theorem step0Run_j0_branch {regions : MemoryRegions} {image : Image}
    {myBase sb outPtr k ret m d : Nat} {cyStep : Nat → Nat} {R : Step0RunBases}
    {OuterInv : Nat → State → Prop} {WinPred : State → Prop} {HandoffPred : Nat → State → Prop}
    {s0 sC : State}
    (hslice : SliceAt image myBase (step0RunCode myBase R))
    (hR : R.SlicesOk image) (hmy : myBase + 130 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hout : BufOk regions image outPtr k true)
    (hdisj_out : outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (hd_eq : m = d + 1)
    (C : Step0RunCalls regions image R sb k OuterInv WinPred HandoffPred cyStep)
    (hra : s0.getReg .x1 = pcAt ret)
    (hpC : sC.pc = pcAt (myBase + 71))
    (h18C : sC.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK))
    (h19C : sC.getReg .x19 = BitVec.ofNat 64 sb)
    (h20C : sC.getReg .x20 = BitVec.ofNat 64 k)
    (h22C : sC.getReg .x22 = BitVec.ofNat 64 outPtr)
    (h23C : sC.getReg .x23 = BitVec.ofNat 64 m)
    (h24C : sC.getReg .x24 = BitVec.ofNat 64 0)
    (hsaveC : ∀ i < 9, rdW sC (sb + OFF_S0_STK + 584 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                   | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25)
    (hcsC : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
      r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → sC.getReg r = s0.getReg r)
    (hDpC : ∀ i < m, 0 < getU sC (dEntryAddr sb i) 14)
    (hT_lt : certifiedTSq m 384 (fun i => getU sC (dEntryAddr sb i) 14) < 2 ^ 128)
    (hWinC : getU sC (dEntryAddr sb 0 + 48) 2 ≤ certifiedTSq m 384 (fun i => getU sC (dEntryAddr sb i) 14) → WinPred sC)
    (hDropC : ∀ s', MemExcept sC s' (CertTSqMod sb) →
      (1 < m →
        let S_pref := ∑ i ∈ Finset.range 1, log2Fp32 (getU sC (dEntryAddr sb i) 14)
        let S_full := ∑ i ∈ Finset.range m, log2Fp32 (getU sC (dEntryAddr sb i) 14)
        (m * S_pref + 4 * m * 1 ≤ 1 * S_full → OuterInv 1 s') ∧
        (¬(m * S_pref + 4 * m * 1 ≤ 1 * S_full) → C.JInv m 1 s')) ∧
      (1 = m → C.JInv m 1 s'))
    (hChkDrop : ∀ sK : State,
      sK.pc = pcAt (myBase + 86) →
      sK.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) →
      sK.getReg .x19 = BitVec.ofNat 64 sb → sK.getReg .x20 = BitVec.ofNat 64 k →
      sK.getReg .x22 = BitVec.ofNat 64 outPtr → sK.getReg .x23 = BitVec.ofNat 64 m →
      sK.getReg .x24 = BitVec.ofNat 64 0 →
      (∀ i < 9, rdW sK (sb + OFF_S0_STK + 584 + 8 * i) =
        match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                     | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                     | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25) →
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
        r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → sK.getReg r = s0.getReg r) →
      (∀ i < m, 0 < getU sK (dEntryAddr sb i) 14) →
      (1 < m →
        let S_pref := ∑ i ∈ Finset.range 1, log2Fp32 (getU sK (dEntryAddr sb i) 14)
        let S_full := ∑ i ∈ Finset.range m, log2Fp32 (getU sK (dEntryAddr sb i) 14)
        (m * S_pref + 4 * m * 1 ≤ 1 * S_full → OuterInv 1 sK) ∧
        (¬(m * S_pref + 4 * m * 1 ≤ 1 * S_full) → C.JInv m 1 sK)) →
      (1 = m → C.JInv m 1 sK) →
      ∃ sf : State, GuardedRunsLe regions image sK sf (s0rCyRem cyStep d + s0rCyOut cyStep (m - 1) + 1210000) (s0rCyRem cyStep d + s0rCyOut cyStep (m - 1) + 1210000) ∧
        sf.pc = pcAt ret ∧ MemExcept sK sf (Step0RunMod sb outPtr k) ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
        Step0RunPost sb outPtr k WinPred HandoffPred sf) :
    ∃ sf : State, GuardedRunsLe regions image sC sf (s0rCyRem cyStep d + s0rCyOut cyStep (m - 1) + 1810020) (s0rCyRem cyStep d + s0rCyOut cyStep (m - 1) + 1810020) ∧
      sf.pc = pcAt ret ∧
      MemExcept sC sf (Step0RunMod sb outPtr k) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      Step0RunPost sb outPtr k WinPred HandoffPred sf := by
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 130, t < (step0RunCode myBase R).length := fun t ht => by rw [step0RunCode_length]; exact ht
  obtain ⟨z0, rz0, hpz0, hmz0, hrz0⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 71) (hfl 71 (by decide)) hpC) hpC
    (by rw [h24C, getReg_x0])
  obtain ⟨z1, rz1, hpz1, hmz1, hx10_z1, hrz1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 72) (hfl 72 (by decide)) hpz0) hpz0 (by decide)
  obtain ⟨z2, rz2, hpz2, hmz2, hx11_z2, hrz2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 73) (hfl 73 (by decide)) hpz1) hpz1 (by decide)
  obtain ⟨z3, rz3, hpz3, hmz3, hx1_z3, hrz3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 74) (hfl 74 (by decide)) hpz2) hpz2
    (pcAt_jl_small (by omega) (by have := hR.hbCertTSq; omega)) (by decide)
  have hmz3_C : z3.mem = sC.mem := hmz3.trans (hmz2.trans (hmz1.trans hmz0))
  have hcs_z3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → z3.getReg r = sC.getReg r := fun r hr h1 =>
    (hrz3 r h1).trans ((hrz2 r (s0r_cs_ne hr).2.2.2.2.1).trans ((hrz1 r (s0r_cs_ne hr).2.2.2.1).trans (hrz0 r)))
  have hT_z3_eq : certifiedTSq m 384 (fun i => getU z3 (dEntryAddr sb i) 14) = certifiedTSq m 384 (fun i => getU sC (dEntryAddr sb i) 14) :=
    s0r_certifiedTSq_congr fun i _ => getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmz3_C]
  have hT_z3 : certifiedTSq m 384 (fun i => getU z3 (dEntryAddr sb i) 14) < 2 ^ 128 := hT_z3_eq.symm ▸ hT_lt
  obtain ⟨sT, rT, hpT, hmT, hcsT, hTSq⟩ := biCertTSq_spec (ret := myBase + 75) hR.hCertTSq hR.hLog2 hR.hExp2 hR.hT.hU.hM.hL.hB
    hR.hbCertTSq hR.hbLog2 hR.hbExp2 mem (by omega) (by omega)
    (fun i hi => (getU_congr (s := z3) (s' := sC) fun _ _ => by unfold rdW MachineState.getMem; rw [hmz3_C]).symm ▸ hDpC i hi)
    hT_z3 (ret_lt_pow64_of_small (by omega)) hpz3 hx1_z3
    (by rw [hrz3 .x10 (by decide), hrz2 .x10 (by decide), hx10_z1, hrz0 .x19, h19C])
    (by rw [hrz3 .x11 (by decide), hx11_z2, hrz1 .x23 (by decide), hrz0 .x23, h23C])
  have hcsT' : ∀ r, IsCalleeSaved r → r ≠ .x1 → sT.getReg r = sC.getReg r := fun r hr h1 => (hcsT r hr).trans (hcs_z3 r hr h1)
  have hmem_sT_sC : MemExcept sC sT (CertTSqMod sb) := fun ad had hn => by
    rw [hmT.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hmz3_C]
  have hsave_sT : ∀ i < 9, rdW sT (sb + OFF_S0_STK + 584 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                   | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25 := fun i hi => by
    rw [hmem_sT_sC.rdW_eq (by unfold OFF_S0_STK REGION_AB_BYTES at *; omega) (by unfold CertTSqMod InRange OFF_S0_STK OFF_T_SQ OFF_DIVTMP; omega)]
    exact hsaveC i hi
  -- Load b_lo, b_hi (D[0][6..7]) and t_lo, t_hi (OFF_T_SQ[0..1]) [68..75]
  have hd0_buf : BufOk regions image (dEntryAddr sb 0) 14 false := (mem.dEntry_ok (j := 0) (by decide)).toRead
  have ht_buf : BufOk regions image (sb + OFF_T_SQ) 2 false :=
    (mem.sub_bufOk (byteOff := OFF_T_SQ) (words := 2) (by unfold OFF_T_SQ; omega) (by unfold OFF_T_SQ REGION_AB_BYTES; omega)).toRead
  obtain ⟨g0, rg0, hpg0, hmg0, h5_g0, hrg0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 75) (hfl 75 (by decide)) hpT) hpT (by decide)
  obtain ⟨g1, rg1, hpg1, hmg1, h5_g1, hrg1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 76) (hfl 76 (by decide)) hpg0) hpg0 (by decide)
  have h5_d0 : g1.getReg .x5 = BitVec.ofNat 64 (dEntryAddr sb 0) := by
    rw [h5_g1, hrg0 .x19 (by decide), hcsT' .x19 (by decide) (by decide), h19C, h5_g0, s0r_lui_053, bv64_add]; unfold dEntryAddr; rw [Nat.mul_zero, Nat.add_zero]
  obtain ⟨g2, rg2, hpg2, hmg2, h6_g2, hrg2⟩ := step_ld_buf_ex (regions := regions) (i := 6) (fetch_of_slice hslice (k := 77) (hfl 77 (by decide)) hpg1) hpg1 hd0_buf (by decide)
    (by rw [h5_d0, show signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 48 by decide, bv64_add]) (by decide)
  obtain ⟨g3, rg3, hpg3, hmg3, h7_g3, hrg3⟩ := step_ld_buf_ex (regions := regions) (i := 7) (fetch_of_slice hslice (k := 78) (hfl 78 (by decide)) hpg2) hpg2 hd0_buf (by decide)
    (by rw [hrg2 .x5 (by decide), h5_d0, show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, bv64_add]) (by decide)
  obtain ⟨g4, rg4, hpg4, hmg4, h5_g4, hrg4⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 79) (hfl 79 (by decide)) hpg3) hpg3 (by decide)
  obtain ⟨g5, rg5, hpg5, hmg5, h5_g5, hrg5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 80) (hfl 80 (by decide)) hpg4) hpg4 (by decide)
  have h5_465 : g5.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := by
    rw [h5_g5, hrg4 .x19 (by decide), hrg3 .x19 (by decide), hrg2 .x19 (by decide), hrg1 .x19 (by decide), hrg0 .x19 (by decide),
        hcsT' .x19 (by decide) (by decide), h19C, h5_g4, s0r_lui_465, bv64_add]
  obtain ⟨g6, rg6, hpg6, hmg6, h28_g6, hrg6⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 81) (hfl 81 (by decide)) hpg5) hpg5 ht_buf (by decide)
    (by rw [h5_465]; exact (s0r_addr_sub sb 1984 (by decide) (by decide)).trans (by unfold OFF_T_SQ; rfl)) (by decide)
  obtain ⟨g7, rg7, hpg7, hmg7, h29_g7, hrg7⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 82) (hfl 82 (by decide)) hpg6) hpg6 ht_buf (by decide)
    (by rw [hrg6 .x5 (by decide), h5_465]; exact (s0r_addr_sub sb 1976 (by decide) (by decide)).trans (by unfold OFF_T_SQ; rfl)) (by decide)
  have hmg7_T : g7.mem = sT.mem := hmg7.trans (hmg6.trans (hmg5.trans (hmg4.trans (hmg3.trans (hmg2.trans (hmg1.trans hmg0))))))
  have hcs_g7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → g7.getReg r = sC.getReg r := fun r hr h1 =>
    (hrg7 r (s0r_cs_ne hr).2.2.2.2.2.2.2.2.2.2).trans ((hrg6 r (s0r_cs_ne hr).2.2.2.2.2.2.2.2.2.1).trans ((hrg5 r (s0r_cs_ne hr).1).trans
      ((hrg4 r (s0r_cs_ne hr).1).trans ((hrg3 r (s0r_cs_ne hr).2.2.1).trans ((hrg2 r (s0r_cs_ne hr).2.1).trans
        ((hrg1 r (s0r_cs_ne hr).1).trans ((hrg0 r (s0r_cs_ne hr).1).trans (hcsT' r hr h1))))))))
  have hb_lo_eq : g7.getReg .x6 = rdW sC (dEntryAddr sb 0 + 48) := by
    rw [hrg7 .x6 (by decide), hrg6 .x6 (by decide), hrg5 .x6 (by decide), hrg4 .x6 (by decide), hrg3 .x6 (by decide), h6_g2]
    have : rdW g1 (dEntryAddr sb 0 + 8 * 6) = rdW sT (dEntryAddr sb 0 + 48) := by unfold rdW MachineState.getMem; rw [hmg1, hmg0]
    rw [this, hmem_sT_sC.rdW_eq (by unfold dEntryAddr OFF_D REGION_AB_BYTES at *; omega) (by unfold CertTSqMod InRange dEntryAddr OFF_D OFF_T_SQ OFF_DIVTMP; omega)]
  have hb_hi_eq : g7.getReg .x7 = rdW sC (dEntryAddr sb 0 + 56) := by
    rw [hrg7 .x7 (by decide), hrg6 .x7 (by decide), hrg5 .x7 (by decide), hrg4 .x7 (by decide), h7_g3]
    have : rdW g2 (dEntryAddr sb 0 + 8 * 7) = rdW sT (dEntryAddr sb 0 + 56) := by unfold rdW MachineState.getMem; rw [hmg2, hmg1, hmg0]
    rw [this, hmem_sT_sC.rdW_eq (by unfold dEntryAddr OFF_D REGION_AB_BYTES at *; omega) (by unfold CertTSqMod InRange dEntryAddr OFF_D OFF_T_SQ OFF_DIVTMP; omega)]
  have ht_lo_eq : g7.getReg .x28 = rdW sT (sb + OFF_T_SQ) := by
    rw [hrg7 .x28 (by decide), h28_g6]; unfold rdW MachineState.getMem; rw [hmg5, hmg4, hmg3, hmg2, hmg1, hmg0, Nat.mul_zero, Nat.add_zero]
  have ht_hi_eq : g7.getReg .x29 = rdW sT (sb + OFF_T_SQ + 8) := by
    rw [h29_g7]; unfold rdW MachineState.getMem; rw [hmg6, hmg5, hmg4, hmg3, hmg2, hmg1, hmg0]
  have hgu_b : getU sC (dEntryAddr sb 0 + 48) 2 = (g7.getReg .x6).toNat + (g7.getReg .x7).toNat * 2 ^ 64 := by
    rw [getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one,
        show 64 * 1 = 64 by decide, show dEntryAddr sb 0 + 48 + 8 * 1 = dEntryAddr sb 0 + 56 by omega, hb_lo_eq, hb_hi_eq]
  have hgu_t : certifiedTSq m 384 (fun i => getU sC (dEntryAddr sb i) 14) = (g7.getReg .x28).toNat + (g7.getReg .x29).toNat * 2 ^ 64 := by
    have h1 : certifiedTSq m 384 (fun i => getU z3 (dEntryAddr sb i) 14) = certifiedTSq m 384 (fun i => getU sC (dEntryAddr sb i) 14) :=
      s0r_certifiedTSq_congr fun i _ => getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmz3_C]
    rw [← h1, ← hTSq, getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one,
        show 64 * 1 = 64 by decide, ht_lo_eq, ht_hi_eq]
  have rpre_g7 := (GuardedRunsLe.of_exact (((rz0.thenDo rz1).thenDo rz2).thenDo rz3)).thenDo
    (rT.thenDo (GuardedRunsLe.of_exact (((((((rg0.thenDo rg1).thenDo rg2).thenDo rg3).thenDo rg4).thenDo rg5).thenDo rg6).thenDo rg7)))
  have hD_sT : ∀ i < m, getU sT (dEntryAddr sb i) 14 = getU sC (dEntryAddr sb i) 14 := fun i hi => getU_congr fun w hw =>
    hmem_sT_sC.rdW_eq (by have := (mem.dEntry_ok (j := i) (by omega)).lt_pow64; omega) (by unfold CertTSqMod InRange dEntryAddr OFF_D OFF_T_SQ OFF_DIVTMP; omega)
  have hCertInAB : ∀ a, CertTSqMod sb a → InRange a sb (sb + REGION_AB_BYTES) := fun a h => by
    unfold CertTSqMod InRange OFF_T_SQ OFF_DIVTMP at h; unfold InRange REGION_AB_BYTES; omega
  -- 3-way compare on (b_hi, b_lo) vs (t_hi, t_lo) [83..85]
  by_cases hlt_hi : (g7.getReg .x7).toNat < (g7.getReg .x29).toNat
  · obtain ⟨w0, rw0, hpw0, hmw0, hrw0⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 83) (hfl 83 (by decide)) hpg7) hpg7 hlt_hi
      (s8m_pcAt_br myBase (fromIdx := 83) (toIdx := 115) (by decide) (by decide))
    have hle_bt : getU sC (dEntryAddr sb 0 + 48) 2 ≤ certifiedTSq m 384 (fun i => getU sC (dEntryAddr sb i) 14) := by
      rw [hgu_b, hgu_t, s0r_uint128_le_iff (g7.getReg .x6).isLt (g7.getReg .x28).isLt]; exact Or.inl hlt_hi
    obtain ⟨sf, rw, hpcf, hmw, hcsf, hpost⟩ := step0Run_win_epi hslice hR hmy mem hout hdisj_out hk1 hk65 hret C.hW_mem (C.hW_out outPtr)
      hpw0 hra ((hrw0 .x18).trans ((hcs_g7 .x18 (by decide) (by decide)).trans h18C))
      ((hrw0 .x19).trans ((hcs_g7 .x19 (by decide) (by decide)).trans h19C))
      ((hrw0 .x20).trans ((hcs_g7 .x20 (by decide) (by decide)).trans h20C))
      ((hrw0 .x22).trans ((hcs_g7 .x22 (by decide) (by decide)).trans h22C))
      (fun i hi => by unfold rdW MachineState.getMem; rw [hmw0, hmg7_T]; exact hsave_sT i hi)
      (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hrw0 r).trans ((hcs_g7 r hr h1).trans (hcsC r hr h1 h18 h19 h20 h21 h22 h23 h24 h25)))
      (C.hW_mem sT w0 (hmw0.trans hmg7_T).symm (C.hW_cert sC sT hmem_sT_sC (hWinC hle_bt)))
    refine ⟨sf, ((rpre_g7.thenDo (GuardedRunsLe.of_exact rw0)).thenDo rw).mono (by omega) (by omega), hpcf,
      fun ad had hn => by
        rw [hmw.rdW_eq had (fun h => hn (Or.inr h))]; have : rdW w0 ad = rdW sT ad := by unfold rdW MachineState.getMem; rw [hmw0, hmg7_T]
        rw [this, hmem_sT_sC.rdW_eq had (fun h => hn (Or.inl (hCertInAB ad h)))],
      hcsf, hpost⟩
  · obtain ⟨w0, rw0, hpw0, hmw0, hrw0⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 83) (hfl 83 (by decide)) hpg7) hpg7 (by omega)
    by_cases hne_hi : g7.getReg .x7 ≠ g7.getReg .x29
    · obtain ⟨w1, rw1, hpw1, hmw1, hrw1⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 84) (hfl 84 (by decide)) hpw0) hpw0
        (by rw [hrw0 .x7, hrw0 .x29]; exact hne_hi) (s8m_pcAt_br myBase (fromIdx := 84) (toIdx := 86) (by decide) (by decide))
      have hmw1_T : w1.mem = sT.mem := hmw1.trans (hmw0.trans hmg7_T)
      have hD_w1 : ∀ i < m, getU w1 (dEntryAddr sb i) 14 = getU sC (dEntryAddr sb i) 14 := fun i hi =>
        (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmw1_T]).trans (hD_sT i hi)
      obtain ⟨sf, rK, hpcf, hmK, hcsf, hpost⟩ := hChkDrop w1 hpw1
        ((hrw1 .x18).trans ((hrw0 .x18).trans ((hcs_g7 .x18 (by decide) (by decide)).trans h18C)))
        ((hrw1 .x19).trans ((hrw0 .x19).trans ((hcs_g7 .x19 (by decide) (by decide)).trans h19C)))
        ((hrw1 .x20).trans ((hrw0 .x20).trans ((hcs_g7 .x20 (by decide) (by decide)).trans h20C)))
        ((hrw1 .x22).trans ((hrw0 .x22).trans ((hcs_g7 .x22 (by decide) (by decide)).trans h22C)))
        ((hrw1 .x23).trans ((hrw0 .x23).trans ((hcs_g7 .x23 (by decide) (by decide)).trans h23C)))
        ((hrw1 .x24).trans ((hrw0 .x24).trans ((hcs_g7 .x24 (by decide) (by decide)).trans h24C)))
        (fun i hi => by unfold rdW MachineState.getMem; rw [hmw1_T]; exact hsave_sT i hi)
        (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hrw1 r).trans ((hrw0 r).trans ((hcs_g7 r hr h1).trans (hcsC r hr h1 h18 h19 h20 h21 h22 h23 h24 h25))))
        (fun i hi => by rw [hD_w1 i hi]; exact hDpC i hi)
        (fun hjlt => by
          have hsp : ∑ i ∈ Finset.range 1, log2Fp32 (getU w1 (dEntryAddr sb i) 14) = ∑ i ∈ Finset.range 1, log2Fp32 (getU sC (dEntryAddr sb i) 14) :=
            Finset.sum_congr rfl fun i hi => by rw [hD_w1 i (by have := Finset.mem_range.mp hi; omega)]
          have hsf : ∑ i ∈ Finset.range m, log2Fp32 (getU w1 (dEntryAddr sb i) 14) = ∑ i ∈ Finset.range m, log2Fp32 (getU sC (dEntryAddr sb i) 14) :=
            Finset.sum_congr rfl fun i hi => by rw [hD_w1 i (Finset.mem_range.mp hi)]
          rw [hsp, hsf]; exact (hDropC w1 (fun ad had hn => by unfold rdW MachineState.getMem at *; rw [hmw1_T]; exact hmem_sT_sC.rdW_eq had hn)).1 hjlt)
        (fun hjeq => (hDropC w1 (fun ad had hn => by unfold rdW MachineState.getMem at *; rw [hmw1_T]; exact hmem_sT_sC.rdW_eq had hn)).2 hjeq)
      refine ⟨sf, ((rpre_g7.thenDo (GuardedRunsLe.of_exact (rw0.thenDo rw1))).thenDo rK).mono (by omega) (by omega), hpcf,
        fun ad had hn => by
          rw [hmK.rdW_eq had hn]; have : rdW w1 ad = rdW sT ad := by unfold rdW MachineState.getMem; rw [hmw1_T]
          rw [this, hmem_sT_sC.rdW_eq had (fun h => hn (Or.inl (hCertInAB ad h)))],
        hcsf, hpost⟩
    · have heq_hi : g7.getReg .x7 = g7.getReg .x29 := by push_neg at hne_hi; exact hne_hi
      obtain ⟨w1, rw1, hpw1, hmw1, hrw1⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 84) (hfl 84 (by decide)) hpw0) hpw0
        (by rw [hrw0 .x7, hrw0 .x29, heq_hi])
      by_cases hle_lo : (g7.getReg .x6).toNat ≤ (g7.getReg .x28).toNat
      · obtain ⟨w2, rw2, hpw2, hmw2, hrw2⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 85) (hfl 85 (by decide)) hpw1) hpw1
          (by rw [hrw1 .x6, hrw0 .x6, hrw1 .x28, hrw0 .x28]; exact hle_lo) (s8m_pcAt_br myBase (fromIdx := 85) (toIdx := 115) (by decide) (by decide))
        have hle_bt : getU sC (dEntryAddr sb 0 + 48) 2 ≤ certifiedTSq m 384 (fun i => getU sC (dEntryAddr sb i) 14) := by
          rw [hgu_b, hgu_t, s0r_uint128_le_iff (g7.getReg .x6).isLt (g7.getReg .x28).isLt]; exact Or.inr ⟨congrArg BitVec.toNat heq_hi, hle_lo⟩
        have hmw2_T : w2.mem = sT.mem := hmw2.trans (hmw1.trans (hmw0.trans hmg7_T))
        obtain ⟨sf, rw, hpcf, hmw, hcsf, hpost⟩ := step0Run_win_epi hslice hR hmy mem hout hdisj_out hk1 hk65 hret C.hW_mem (C.hW_out outPtr)
          hpw2 hra ((hrw2 .x18).trans ((hrw1 .x18).trans ((hrw0 .x18).trans ((hcs_g7 .x18 (by decide) (by decide)).trans h18C))))
          ((hrw2 .x19).trans ((hrw1 .x19).trans ((hrw0 .x19).trans ((hcs_g7 .x19 (by decide) (by decide)).trans h19C))))
          ((hrw2 .x20).trans ((hrw1 .x20).trans ((hrw0 .x20).trans ((hcs_g7 .x20 (by decide) (by decide)).trans h20C))))
          ((hrw2 .x22).trans ((hrw1 .x22).trans ((hrw0 .x22).trans ((hcs_g7 .x22 (by decide) (by decide)).trans h22C))))
          (fun i hi => by unfold rdW MachineState.getMem; rw [hmw2_T]; exact hsave_sT i hi)
          (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hrw2 r).trans ((hrw1 r).trans ((hrw0 r).trans ((hcs_g7 r hr h1).trans (hcsC r hr h1 h18 h19 h20 h21 h22 h23 h24 h25)))))
          (C.hW_mem sT w2 hmw2_T.symm (C.hW_cert sC sT hmem_sT_sC (hWinC hle_bt)))
        refine ⟨sf, ((rpre_g7.thenDo (GuardedRunsLe.of_exact ((rw0.thenDo rw1).thenDo rw2))).thenDo rw).mono (by omega) (by omega), hpcf,
          fun ad had hn => by
            rw [hmw.rdW_eq had (fun h => hn (Or.inr h))]; have : rdW w2 ad = rdW sT ad := by unfold rdW MachineState.getMem; rw [hmw2_T]
            rw [this, hmem_sT_sC.rdW_eq had (fun h => hn (Or.inl (hCertInAB ad h)))],
          hcsf, hpost⟩
      · obtain ⟨w2, rw2, hpw2, hmw2, hrw2⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 85) (hfl 85 (by decide)) hpw1) hpw1
          (by rw [hrw1 .x6, hrw0 .x6, hrw1 .x28, hrw0 .x28]; omega)
        have hmw2_T : w2.mem = sT.mem := hmw2.trans (hmw1.trans (hmw0.trans hmg7_T))
        have hD_w2 : ∀ i < m, getU w2 (dEntryAddr sb i) 14 = getU sC (dEntryAddr sb i) 14 := fun i hi =>
          (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmw2_T]).trans (hD_sT i hi)
        obtain ⟨sf, rK, hpcf, hmK, hcsf, hpost⟩ := hChkDrop w2 hpw2
          ((hrw2 .x18).trans ((hrw1 .x18).trans ((hrw0 .x18).trans ((hcs_g7 .x18 (by decide) (by decide)).trans h18C))))
          ((hrw2 .x19).trans ((hrw1 .x19).trans ((hrw0 .x19).trans ((hcs_g7 .x19 (by decide) (by decide)).trans h19C))))
          ((hrw2 .x20).trans ((hrw1 .x20).trans ((hrw0 .x20).trans ((hcs_g7 .x20 (by decide) (by decide)).trans h20C))))
          ((hrw2 .x22).trans ((hrw1 .x22).trans ((hrw0 .x22).trans ((hcs_g7 .x22 (by decide) (by decide)).trans h22C))))
          ((hrw2 .x23).trans ((hrw1 .x23).trans ((hrw0 .x23).trans ((hcs_g7 .x23 (by decide) (by decide)).trans h23C))))
          ((hrw2 .x24).trans ((hrw1 .x24).trans ((hrw0 .x24).trans ((hcs_g7 .x24 (by decide) (by decide)).trans h24C))))
          (fun i hi => by unfold rdW MachineState.getMem; rw [hmw2_T]; exact hsave_sT i hi)
          (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hrw2 r).trans ((hrw1 r).trans ((hrw0 r).trans ((hcs_g7 r hr h1).trans (hcsC r hr h1 h18 h19 h20 h21 h22 h23 h24 h25)))))
          (fun i hi => by rw [hD_w2 i hi]; exact hDpC i hi)
          (fun hjlt => by
            have hsp : ∑ i ∈ Finset.range 1, log2Fp32 (getU w2 (dEntryAddr sb i) 14) = ∑ i ∈ Finset.range 1, log2Fp32 (getU sC (dEntryAddr sb i) 14) :=
              Finset.sum_congr rfl fun i hi => by rw [hD_w2 i (by have := Finset.mem_range.mp hi; omega)]
            have hsf : ∑ i ∈ Finset.range m, log2Fp32 (getU w2 (dEntryAddr sb i) 14) = ∑ i ∈ Finset.range m, log2Fp32 (getU sC (dEntryAddr sb i) 14) :=
              Finset.sum_congr rfl fun i hi => by rw [hD_w2 i (Finset.mem_range.mp hi)]
            rw [hsp, hsf]; exact (hDropC w2 (fun ad had hn => by unfold rdW MachineState.getMem at *; rw [hmw2_T]; exact hmem_sT_sC.rdW_eq had hn)).1 hjlt)
          (fun hjeq => (hDropC w2 (fun ad had hn => by unfold rdW MachineState.getMem at *; rw [hmw2_T]; exact hmem_sT_sC.rdW_eq had hn)).2 hjeq)
        refine ⟨sf, ((rpre_g7.thenDo (GuardedRunsLe.of_exact ((rw0.thenDo rw1).thenDo rw2))).thenDo rK).mono (by omega) (by omega), hpcf,
          fun ad had hn => by
            rw [hmK.rdW_eq had hn]; have : rdW w2 ad = rdW sT ad := by unfold rdW MachineState.getMem; rw [hmw2_T]
            rw [this, hmem_sT_sC.rdW_eq had (fun h => hn (Or.inl (hCertInAB ad h)))],
          hcsf, hpost⟩

end Submission.Step0
