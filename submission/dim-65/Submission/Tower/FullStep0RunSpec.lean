import Submission.Step0.Step0Run

/-!
# Disjoint-`outPtr` Top-Level Step 0 Driver Specification (`FullStep0RunSpec`)

Non-breaking companion to `Submission.Step0.Step0Run` fixing the missing disjointness guard
`(outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr)` on `Step0RunCalls.hW_out` WITHOUT
modifying `Submission/Step0/*` or invalidating `Step0Bundle` / `FullImage` / `FullStep1*`!

Reuses `step0RunCode`, `Step0RunBases`, `Step0RunMod`, `Step0RunPost`, `step0RunPro_spec`,
`step0Run_win_epi`, and `step0Run_handoff_epi` verbatim from `Submission.Step0.Step0RunEpi`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0

/-- Compositional call contract for `step0RunCode` (`1 ≤ k ≤ 65`) with the disjointness guard
`outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr` on `hW_out`. -/
structure Step0RunCallsDisj (regions : MemoryRegions) (image : Image) (R : Step0RunBases)
    (sb k : Nat) (OuterInv : Nat → State → Prop) (WinPred : State → Prop)
    (HandoffPred : Nat → State → Prop) (cyStep : Nat → Nat) : Type where
  JInv      : Nat → Nat → State → Prop
  JMid      : Nat → Nat → State → Prop
  JLLL      : Nat → Nat → State → Prop
  hO_mem    : ∀ m s1 s2, s1.mem = s2.mem → OuterInv m s1 → OuterInv m s2
  hO_stk    : ∀ m s1 s2, MemExcept s1 s2 (fun a => InRange a (sb + OFF_S0_STK + 584) (sb + OFF_S0_STK + 656)) → OuterInv m s1 → OuterInv m s2
  hJ_mem    : ∀ m j s1 s2, s1.mem = s2.mem → JInv m j s1 → JInv m j s2
  hM_mem    : ∀ m j s1 s2, s1.mem = s2.mem → JMid m j s1 → JMid m j s2
  hL_mem    : ∀ m j s1 s2, s1.mem = s2.mem → JLLL m j s1 → JLLL m j s2
  hW_mem    : ∀ s1 s2, s1.mem = s2.mem → WinPred s1 → WinPred s2
  hH_mem    : ∀ m s1 s2, s1.mem = s2.mem → HandoffPred m s1 → HandoffPred m s2
  win_m1    : ∀ s, OuterInv 1 s → WinPred s
  small28   : ∀ m, 2 ≤ m → m ≤ 28 → CallStep regions image sb R.T.bS8Prim28 584 (cyStep m) (OuterInv m) WinPred
    (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
      s.getReg .x12 = 0#64 ∧ s.getReg .x13 = BitVec.ofNat 64 m)
  small39   : ∀ m, 29 ≤ m → m ≤ 39 → CallStep regions image sb R.bUVec28 584 (cyStep m) (OuterInv m) WinPred
    (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
      s.getReg .x12 = 0#64 ∧ s.getReg .x13 = BitVec.ofNat 64 m ∧ s.getReg .x14 = 2#64)
  j_start   : ∀ m, 40 ≤ m → m ≤ k → ∀ s, OuterInv m s → JInv m 0 s
  j_uvec28  : ∀ m j, 40 ≤ m → m ≤ k → j < m → 29 ≤ m - j →
    CallStep regions image sb R.bUVec28 584 (cyStep (m - j)) (JInv m j) (JMid m j)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 j ∧ s.getReg .x13 = BitVec.ofNat 64 (m - j) ∧ s.getReg .x14 = 4#64)
  j_s8p28   : ∀ m j, 40 ≤ m → m ≤ k → j < m → 2 ≤ m - j → m - j < 29 →
    CallStep regions image sb R.T.bS8Prim28 584 (cyStep (m - j)) (JInv m j) (JMid m j)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 j ∧ s.getReg .x13 = BitVec.ofNat 64 (m - j))
  j_rem1    : ∀ m j, 40 ≤ m → m ≤ k → j < m → m - j < 2 → ∀ s, JInv m j s → JMid m j s
  j_postLLL : ∀ m j, 40 ≤ m → m ≤ k → j < m →
    CallStep regions image sb R.T.U.M.bLLL 584 (10 ^ 18) (JMid m j) (JLLL m j)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = 0#64 ∧ s.getReg .x13 = BitVec.ofNat 64 m ∧
        s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64)
  j_chol    : ∀ m j, 40 ≤ m → m ≤ k → j < m →
    CallStep regions image sb R.bCholRef 584 (10 ^ 18) (JLLL m j)
      (fun s => (∀ i < m, 0 < getU s (dEntryAddr sb i) 14) ∧
        (j = 0 →
          certifiedTSq m 384 (fun i => getU s (dEntryAddr sb i) 14) < 2 ^ 128 ∧
          (getU s (dEntryAddr sb 0 + 48) 2 ≤ certifiedTSq m 384 (fun i => getU s (dEntryAddr sb i) 14) → WinPred s) ∧
          (∀ s', MemExcept s s' (CertTSqMod sb) →
            (j + 1 < m →
              let S_pref := ∑ i ∈ Finset.range (j + 1), log2Fp32 (getU s (dEntryAddr sb i) 14)
              let S_full := ∑ i ∈ Finset.range m, log2Fp32 (getU s (dEntryAddr sb i) 14)
              (m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full → OuterInv (j + 1) s') ∧
              (¬(m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full) → JInv m (j + 1) s')) ∧
            (j + 1 = m → JInv m (j + 1) s'))) ∧
        (j ≠ 0 →
          (j + 1 < m →
            let S_pref := ∑ i ∈ Finset.range (j + 1), log2Fp32 (getU s (dEntryAddr sb i) 14)
            let S_full := ∑ i ∈ Finset.range m, log2Fp32 (getU s (dEntryAddr sb i) 14)
            (m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full → OuterInv (j + 1) s) ∧
            (¬(m * S_pref + 4 * m * (j + 1) ≤ (j + 1) * S_full) → JInv m (j + 1) s)) ∧
          (j + 1 = m → JInv m (j + 1) s)))
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = 0#64 ∧ s.getReg .x13 = BitVec.ofNat 64 m)
  j_handoff : ∀ m, 40 ≤ m → m ≤ k → ∀ s, JInv m m s →
    HandoffPred m s ∧
    (∀ i < m, 0 < getU s (dEntryAddr sb i) 14) ∧
    certifiedTSq m 384 (fun i => getU s (dEntryAddr sb i) 14) < 2 ^ 128 ∧
    384 * 2 ^ 32 ≤ (∑ i ∈ Finset.range m, log2Fp32 (getU s (dEntryAddr sb i) 14)) / m + 9 ∧
    ((∑ i ∈ Finset.range m, log2Fp32 (getU s (dEntryAddr sb i) 14)) / m + 9 - 384 * 2 ^ 32) / 2 ^ 32 < 95
  hW_cert   : ∀ s1 s2, MemExcept s1 s2 (CertTSqMod sb) → WinPred s1 → WinPred s2
  hO_pref   : ∀ m s1 s2, MemExcept s1 s2 (fun a => InRange a (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 576)) → OuterInv m s1 → OuterInv m s2
  hJ_pref   : ∀ m j s1 s2, MemExcept s1 s2 (fun a => InRange a (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 576)) → JInv m j s1 → JInv m j s2
  hH_post   : ∀ m s1 s2, MemExcept s1 s2 (fun a => InRange a (sb + Step0.OFF_B_ORIG) (sb + Step0.OFF_B_ORIG + 32 * 65 * 65) ∨
    InRange a (sb + Step0.OFF_M_ACTIVE) (sb + Step0.OFF_M_ACTIVE + 8) ∨ CertTSqMod sb a ∨
    InRange a sb (sb + 16) ∨ InRange a (sb + OFF_S0_STK + 512) (sb + OFF_S0_STK + 568)) →
    HandoffPred m s1 → HandoffPred m s2
  hW_out    : ∀ outPtr, (outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr) →
    ∀ s1 s2, MemOnlyIn s1 s2 outPtr (outPtr + 8 * k) → WinPred s1 → WinPred s2

private theorem s0rd_sub_ofNat_eq {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  have h : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem step0Run_chk_drop_disj {regions : MemoryRegions} {image : Image}
    {myBase sb outPtr k ret m j d : Nat} {cyStep : Nat → Nat} {R : Step0RunBases}
    {OuterInv : Nat → State → Prop} {WinPred : State → Prop} {HandoffPred : Nat → State → Prop}
    {s0 sK : State}
    (hslice : SliceAt image myBase (step0RunCode myBase R))
    (hR : R.SlicesOk image) (hmy : myBase + 130 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk65 : k ≤ 65) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (hjm : j < m) (hrem_eq : m - j = d + 1)
    (C : Step0RunCallsDisj regions image R sb k OuterInv WinPred HandoffPred cyStep)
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

private theorem step0Run_j0_branch_disj {regions : MemoryRegions} {image : Image}
    {myBase sb outPtr k ret m d : Nat} {cyStep : Nat → Nat} {R : Step0RunBases}
    {OuterInv : Nat → State → Prop} {WinPred : State → Prop} {HandoffPred : Nat → State → Prop}
    {s0 sC : State}
    (hslice : SliceAt image myBase (step0RunCode myBase R))
    (hR : R.SlicesOk image) (hmy : myBase + 130 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hout : BufOk regions image outPtr k true)
    (hdisj_out : outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (hd_eq : m = d + 1)
    (C : Step0RunCallsDisj regions image R sb k OuterInv WinPred HandoffPred cyStep)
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
    rw [hmem_sT_sC.rdW_eq (by unfold OFF_S0_STK REGION_AB_BYTES at *; omega) (by unfold CertTSqMod InRange OFF_S0_STK Step0.OFF_T_SQ OFF_DIVTMP; omega)]
    exact hsaveC i hi
  have hd0_buf : BufOk regions image (dEntryAddr sb 0) 14 false := (mem.dEntry_ok (j := 0) (by decide)).toRead
  have ht_buf : BufOk regions image (sb + Step0.OFF_T_SQ) 2 false :=
    (mem.sub_bufOk (byteOff := Step0.OFF_T_SQ) (words := 2) (by unfold Step0.OFF_T_SQ; omega) (by unfold Step0.OFF_T_SQ REGION_AB_BYTES; omega)).toRead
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
    (by rw [h5_465]; exact (s0r_addr_sub sb 1984 (by decide) (by decide)).trans (by unfold Step0.OFF_T_SQ; rfl)) (by decide)
  obtain ⟨g7, rg7, hpg7, hmg7, h29_g7, hrg7⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 82) (hfl 82 (by decide)) hpg6) hpg6 ht_buf (by decide)
    (by rw [hrg6 .x5 (by decide), h5_465]; exact (s0r_addr_sub sb 1976 (by decide) (by decide)).trans (by unfold Step0.OFF_T_SQ; rfl)) (by decide)
  have hmg7_T : g7.mem = sT.mem := hmg7.trans (hmg6.trans (hmg5.trans (hmg4.trans (hmg3.trans (hmg2.trans (hmg1.trans hmg0))))))
  have hcs_g7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → g7.getReg r = sC.getReg r := fun r hr h1 =>
    (hrg7 r (s0r_cs_ne hr).2.2.2.2.2.2.2.2.2.2).trans ((hrg6 r (s0r_cs_ne hr).2.2.2.2.2.2.2.2.2.1).trans ((hrg5 r (s0r_cs_ne hr).1).trans
      ((hrg4 r (s0r_cs_ne hr).1).trans ((hrg3 r (s0r_cs_ne hr).2.2.1).trans ((hrg2 r (s0r_cs_ne hr).2.1).trans
        ((hrg1 r (s0r_cs_ne hr).1).trans ((hrg0 r (s0r_cs_ne hr).1).trans (hcsT' r hr h1))))))))
  have hb_lo_eq : g7.getReg .x6 = rdW sC (dEntryAddr sb 0 + 48) := by
    rw [hrg7 .x6 (by decide), hrg6 .x6 (by decide), hrg5 .x6 (by decide), hrg4 .x6 (by decide), hrg3 .x6 (by decide), h6_g2]
    have : rdW g1 (dEntryAddr sb 0 + 8 * 6) = rdW sT (dEntryAddr sb 0 + 48) := by unfold rdW MachineState.getMem; rw [hmg1, hmg0]
    rw [this, hmem_sT_sC.rdW_eq (by unfold dEntryAddr OFF_D REGION_AB_BYTES at *; omega) (by unfold CertTSqMod InRange dEntryAddr OFF_D Step0.OFF_T_SQ OFF_DIVTMP; omega)]
  have hb_hi_eq : g7.getReg .x7 = rdW sC (dEntryAddr sb 0 + 56) := by
    rw [hrg7 .x7 (by decide), hrg6 .x7 (by decide), hrg5 .x7 (by decide), hrg4 .x7 (by decide), h7_g3]
    have : rdW g2 (dEntryAddr sb 0 + 8 * 7) = rdW sT (dEntryAddr sb 0 + 56) := by unfold rdW MachineState.getMem; rw [hmg2, hmg1, hmg0]
    rw [this, hmem_sT_sC.rdW_eq (by unfold dEntryAddr OFF_D REGION_AB_BYTES at *; omega) (by unfold CertTSqMod InRange dEntryAddr OFF_D Step0.OFF_T_SQ OFF_DIVTMP; omega)]
  have ht_lo_eq : g7.getReg .x28 = rdW sT (sb + Step0.OFF_T_SQ) := by
    rw [hrg7 .x28 (by decide), h28_g6]; unfold rdW MachineState.getMem; rw [hmg5, hmg4, hmg3, hmg2, hmg1, hmg0, Nat.mul_zero, Nat.add_zero]
  have ht_hi_eq : g7.getReg .x29 = rdW sT (sb + Step0.OFF_T_SQ + 8) := by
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
    hmem_sT_sC.rdW_eq (by have := (mem.dEntry_ok (j := i) (by omega)).lt_pow64; omega) (by unfold CertTSqMod InRange dEntryAddr OFF_D Step0.OFF_T_SQ OFF_DIVTMP; omega)
  have hCertInAB : ∀ a, CertTSqMod sb a → InRange a sb (sb + REGION_AB_BYTES) := fun a h => by
    unfold CertTSqMod InRange Step0.OFF_T_SQ OFF_DIVTMP at h; unfold InRange REGION_AB_BYTES; omega
  by_cases hlt_hi : (g7.getReg .x7).toNat < (g7.getReg .x29).toNat
  · obtain ⟨w0, rw0, hpw0, hmw0, hrw0⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 83) (hfl 83 (by decide)) hpg7) hpg7 hlt_hi
      (s8m_pcAt_br myBase (fromIdx := 83) (toIdx := 115) (by decide) (by decide))
    have hle_bt : getU sC (dEntryAddr sb 0 + 48) 2 ≤ certifiedTSq m 384 (fun i => getU sC (dEntryAddr sb i) 14) := by
      rw [hgu_b, hgu_t, s0r_uint128_le_iff (g7.getReg .x6).isLt (g7.getReg .x28).isLt]; exact Or.inl hlt_hi
    obtain ⟨sf, rw, hpcf, hmw, hcsf, hpost⟩ := step0Run_win_epi hslice hR hmy mem hout hdisj_out hk1 hk65 hret C.hW_mem (C.hW_out outPtr hdisj_out)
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
        obtain ⟨sf, rw, hpcf, hmw, hcsf, hpost⟩ := step0Run_win_epi hslice hR hmy mem hout hdisj_out hk1 hk65 hret C.hW_mem (C.hW_out outPtr hdisj_out)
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

/-- **Verified Specification of Locked `step0RunCode` (`130` instrs)** with disjoint `outPtr`
guard on `hW_out`. -/
theorem step0Run_spec_disj {regions : MemoryRegions} {image : Image}
    {myBase sb inPtr outPtr k ret : Nat} {cyStep : Nat → Nat} {R : Step0RunBases}
    {OuterInv : Nat → State → Prop} {WinPred : State → Prop} {HandoffPred : Nat → State → Prop} {s0 : State}
    (hslice : SliceAt image myBase (step0RunCode myBase R))
    (hR : R.SlicesOk image) (hmy : myBase + 130 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hin : BufOk regions image inPtr (1 + k * k) false)
    (hout : BufOk regions image outPtr k true)
    (hdisj_in : inPtr + 8 * (1 + k * k) ≤ sb ∨ sb + REGION_AB_BYTES ≤ inPtr)
    (hdisj_out : outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hLoadInv : ∀ sL : State,
      (∀ r < k, ∀ c < k, getS sL (bEntryAddr sb k r c) 4 = (rdW s0 (inPtr + 8 + 8 * (c * k + r))).toInt) →
      OuterInv k sL)
    (C : Step0RunCallsDisj regions image R sb k OuterInv WinPred HandoffPred cyStep)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 inPtr) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 outPtr)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 sb) :
    let cyTot := s0rCyOut cyStep k + 200000
    ∃ sf : State, GuardedRunsLe regions image s0 sf cyTot cyTot ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (Step0RunMod sb outPtr k) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      Step0RunPost sb outPtr k WinPred HandoffPred sf := by
  intro cyTot
  have hsb := mem.hsb_lt
  have hfl : ∀ t < 130, t < (step0RunCode myBase R).length := fun t ht => by rw [step0RunCode_length]; exact ht
  have hsl_pro : SliceAt image myBase step0RunPro := hslice.of_subslice_eq (off := 0) (by rw [step0RunCode_length]; decide) rfl
  obtain ⟨s1, r1, hp1, hm1, h18_1, h19_1, h20_1, h21_1, h22_1, h23_1, hcs1, hsave1⟩ :=
    step0RunPro_spec hsl_pro mem hpc hra hx10 hx11 hx12 hx13
  obtain ⟨l1, rl1, hpl1, hml1, hx10_l1, hrl1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hp1) hp1 (by decide)
  obtain ⟨l2, rl2, hpl2, hml2, hx11_l2, hrl2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpl1) hpl1 (by decide)
  obtain ⟨l3, rl3, hpl3, hml3, hx12_l3, hrl3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpl2) hpl2 (by decide)
  obtain ⟨l4, rl4, hpl4, hml4, hx1_l4, hrl4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpl3) hpl3
    (pcAt_jl_small (by omega) (by have := hR.hbLoadInput; omega)) (by decide)
  have hml4_1 : l4.mem = s1.mem := hml4.trans (hml3.trans (hml2.trans hml1))
  have hcs_l4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → l4.getReg r = s1.getReg r := fun r hr h1 =>
    (hrl4 r h1).trans ((hrl3 r (s0r_cs_ne hr).2.2.2.2.2.1).trans ((hrl2 r (s0r_cs_ne hr).2.2.2.2.1).trans (hrl1 r (s0r_cs_ne hr).2.2.2.1)))
  have hin_data : BufOk regions image (inPtr + 8) (k * k) false := by
    have h := hin.sub (off := 1) (n := k * k) (by omega); rwa [Nat.mul_one] at h
  obtain ⟨sL, rL, hpL, hmL, hcsL, hBL⟩ := fpLoadInput_spec (ret := myBase + 21) hR.hLoadInput mem hin_data
    (by rcases hdisj_in with h | h; exact Or.inl (by unfold Step0.OFF_PB0; omega); exact Or.inr (by unfold Step0.OFF_PB0 REGION_AB_BYTES at *; have := Nat.mul_le_mul hk65 hk65; omega))
    hk1 hk65 (ret_lt_pow64_of_small (by omega)) hpl4 hx1_l4
    (by rw [hrl4 .x10 (by decide), hrl3 .x10 (by decide), hrl2 .x10 (by decide), hx10_l1, h21_1])
    (by rw [hrl4 .x11 (by decide), hrl3 .x11 (by decide), hx11_l2, hrl1 .x20 (by decide), h20_1])
    (by rw [hrl4 .x12 (by decide), hx12_l3, hrl2 .x19 (by decide), hrl1 .x19 (by decide), h19_1])
  have hcsL_1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → sL.getReg r = s1.getReg r := fun r hr h1 => (hcsL r hr).trans (hcs_l4 r hr h1)
  have hOuter_sL : OuterInv k sL := hLoadInv sL fun r hr c hc => by
    rw [hBL r hr c hc]
    have : rdW l4 (inPtr + 8 + 8 * (c * k + r)) = rdW s1 (inPtr + 8 + 8 * (c * k + r)) := by unfold rdW MachineState.getMem; rw [hml4_1]
    rw [this, hm1.rdW_eq (by have := hin.lt_pow64; have : c * k + r < k * k := (by nlinarith); omega)
      (by unfold InRange OFF_S0_STK REGION_AB_BYTES at *; have : c * k + r < k * k := (by nlinarith); rcases hdisj_in with h | h <;> omega)]
  have hsave_sL : ∀ i < 9, rdW sL (sb + OFF_S0_STK + 584 + 8 * i) =
      match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                   | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                   | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25 := fun i hi => by
    rw [hmL _ (by unfold OFF_S0_STK REGION_AB_BYTES at *; omega) (Or.inr (by unfold OFF_S0_STK Step0.OFF_PB0; have := Nat.mul_le_mul hk65 hk65; omega))]
    have : rdW l4 (sb + OFF_S0_STK + 584 + 8 * i) = rdW s1 (sb + OFF_S0_STK + 584 + 8 * i) := by unfold rdW MachineState.getMem; rw [hml4_1]
    rw [this]; exact hsave1 i hi
  have houter : ∀ m, 1 ≤ m → m ≤ k → ∀ sO : State,
      sO.pc = pcAt (myBase + 21) →
      sO.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) →
      sO.getReg .x19 = BitVec.ofNat 64 sb → sO.getReg .x20 = BitVec.ofNat 64 k →
      sO.getReg .x22 = BitVec.ofNat 64 outPtr → sO.getReg .x23 = BitVec.ofNat 64 m →
      (∀ i < 9, rdW sO (sb + OFF_S0_STK + 584 + 8 * i) =
        match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                     | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                     | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25) →
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
        r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → sO.getReg r = s0.getReg r) →
      OuterInv m sO →
      ∃ sf : State, GuardedRunsLe regions image sO sf (s0rCyOut cyStep m) (s0rCyOut cyStep m) ∧
        sf.pc = pcAt ret ∧
        MemExcept sO sf (Step0RunMod sb outPtr k) ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
        Step0RunPost sb outPtr k WinPred HandoffPred sf := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 hmk sO hpO h18O h19O h20O h22O h23O hsaveO hcsO hInvO
      obtain ⟨p1, rp1, hpp1, hmp1, h5_p1, hrp1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpO) hpO (by decide)
      by_cases hm_eq1 : m = 1
      · obtain ⟨p2, rp2, hpp2, hmp2, hrp2⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpp1) hpp1
          (by rw [hrp1 .x23 (by decide), h23O, h5_p1, hm_eq1]; decide) (s8m_pcAt_br myBase (fromIdx := 22) (toIdx := 115) (by decide) (by decide))
        have hmp2_O : p2.mem = sO.mem := hmp2.trans hmp1
        obtain ⟨sf, rw, hpcf, hmw, hcsf, hpost⟩ := step0Run_win_epi hslice hR hmy mem hout hdisj_out hk1 hk65 hret C.hW_mem (C.hW_out outPtr hdisj_out)
          hpp2 hra ((hrp2 .x18).trans ((hrp1 .x18 (by decide)).trans h18O)) ((hrp2 .x19).trans ((hrp1 .x19 (by decide)).trans h19O))
          ((hrp2 .x20).trans ((hrp1 .x20 (by decide)).trans h20O)) ((hrp2 .x22).trans ((hrp1 .x22 (by decide)).trans h22O))
          (fun i hi => by unfold rdW MachineState.getMem; rw [hmp2_O]; exact hsaveO i hi)
          (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hrp2 r).trans ((hrp1 r (s0r_cs_ne hr).1).trans (hcsO r hr h1 h18 h19 h20 h21 h22 h23 h24 h25)))
          (C.hW_mem sO p2 hmp2_O.symm (C.win_m1 sO (hm_eq1 ▸ hInvO)))
        refine ⟨sf, ((GuardedRunsLe.of_exact (rp1.thenDo rp2)).thenDo rw).mono (by rw [hm_eq1]; unfold s0rCyOut s0rCyM s0rCyRem s0rCyJ; simp only [Finset.range_one, Finset.sum_singleton]; omega) (by rw [hm_eq1]; unfold s0rCyOut s0rCyM s0rCyRem s0rCyJ; simp only [Finset.range_one, Finset.sum_singleton]; omega),
          hpcf, fun ad had hn => by rw [hmw.rdW_eq had (fun h => hn (Or.inr h))]; unfold rdW MachineState.getMem; rw [hmp2_O], hcsf, hpost⟩
      · have hm2 : 2 ≤ m := by omega
        obtain ⟨p2, rp2, hpp2, hmp2, hrp2⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpp1) hpp1
          (by rw [hrp1 .x23 (by decide), h23O, h5_p1]; intro h; have h1 := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega), show (signExtend12 (1 : BitVec 12)).toNat = 1 by decide] at h1; omega)
        obtain ⟨p3, rp3, hpp3, hmp3, h5_p3, hrp3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpp2) hpp2 (by decide)
        by_cases hm28 : m ≤ 28
        · obtain ⟨p4, rp4, hpp4, hmp4, hrp4⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpp3) hpp3
            (by rw [hrp3 .x23 (by decide), hrp2 .x23, hrp1 .x23 (by decide), h23O, h5_p3, bv64_toNat_eq (by omega), show (signExtend12 (29 : BitVec 12)).toNat = 29 by decide]; omega)
          obtain ⟨q1, rq1, hpq1, hmq1, hx10_1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpp4) hpp4 (by decide)
          obtain ⟨q2, rq2, hpq2, hmq2, hx11_2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpq1) hpq1 (by decide)
          obtain ⟨q3, rq3, hpq3, hmq3, hx12_3, hrq3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpq2) hpq2 (by decide)
          obtain ⟨q4, rq4, hpq4, hmq4, hx13_4, hrq4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpq3) hpq3 (by decide)
          obtain ⟨q5, rq5, hpq5, hmq5, hx1_5, hrq5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpq4) hpq4
            (pcAt_jl_small (by omega) (by have := hR.hT.hbS8Prim; omega)) (by decide)
          have hmq5_O : q5.mem = sO.mem := hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans (hmq1.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))))))
          have hcs_q5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → q5.getReg r = sO.getReg r := fun r hr h1 =>
            (hrq5 r h1).trans ((hrq4 r (s0r_cs_ne hr).2.2.2.2.2.2.1).trans ((hrq3 r (s0r_cs_ne hr).2.2.2.2.2.1).trans ((hrq2 r (s0r_cs_ne hr).2.2.2.2.1).trans
              ((hrq1 r (s0r_cs_ne hr).2.2.2.1).trans ((hrp4 r).trans ((hrp3 r (s0r_cs_ne hr).1).trans ((hrp2 r).trans (hrp1 r (s0r_cs_ne hr).1))))))))
          obtain ⟨sP, rP, hpP, hmP, hcsP, hWinP⟩ := (C.small28 m hm2 hm28).run q5 (myBase + 30) (ret_lt_pow64_of_small (by omega)) hpq5
            hx1_5
            ⟨by rw [hrq5 .x10 (by decide), hrq4 .x10 (by decide), hrq3 .x10 (by decide), hrq2 .x10 (by decide), hx10_1, hrp4 .x19, hrp3 .x19 (by decide), hrp2 .x19, hrp1 .x19 (by decide), h19O],
             by rw [hrq5 .x11 (by decide), hrq4 .x11 (by decide), hrq3 .x11 (by decide), hx11_2, hrq1 .x20 (by decide), hrp4 .x20, hrp3 .x20 (by decide), hrp2 .x20, hrp1 .x20 (by decide), h20O],
             by rw [hrq5 .x12 (by decide), hrq4 .x12 (by decide), hx12_3]; decide,
             by rw [hrq5 .x13 (by decide), hx13_4, hrq3 .x23 (by decide), hrq2 .x23 (by decide), hrq1 .x23 (by decide), hrp4 .x23, hrp3 .x23 (by decide), hrp2 .x23, hrp1 .x23 (by decide), h23O]⟩
            (C.hO_mem m sO q5 hmq5_O.symm hInvO)
          obtain ⟨q6, rq6, hpq6, hmq6, hrq6⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpP) hpP
            (s8m_pcAt_jl myBase (fromIdx := 30) (toIdx := 115) (by decide) (by decide))
          have hcs_q6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → q6.getReg r = sO.getReg r := fun r hr h1 => (hrq6 r).trans ((hcsP r hr).trans (hcs_q5 r hr h1))
          obtain ⟨sf, rw, hpcf, hmw, hcsf, hpost⟩ := step0Run_win_epi hslice hR hmy mem hout hdisj_out hk1 hk65 hret C.hW_mem (C.hW_out outPtr hdisj_out)
            hpq6 hra ((hcs_q6 .x18 (by decide) (by decide)).trans h18O) ((hcs_q6 .x19 (by decide) (by decide)).trans h19O)
            ((hcs_q6 .x20 (by decide) (by decide)).trans h20O) ((hcs_q6 .x22 (by decide) (by decide)).trans h22O)
            (fun i hi => by have : rdW q6 (sb + OFF_S0_STK + 584 + 8 * i) = rdW sP (sb + OFF_S0_STK + 584 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmq6]
                            rw [this, hmP.rdW_eq (by unfold OFF_S0_STK REGION_AB_BYTES at *; omega) (by unfold S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX; omega)]
                            unfold rdW MachineState.getMem; rw [hmq5_O]; exact hsaveO i hi)
            (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hcs_q6 r hr h1).trans (hcsO r hr h1 h18 h19 h20 h21 h22 h23 h24 h25))
            (C.hW_mem sP q6 hmq6.symm hWinP)
          have rpre := (((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5
          have hcy28 : 9 + cyStep m + 1 + 600 ≤ s0rCyOut cyStep m := by
            have h1 := s0rCyM_le_out cyStep (by omega : 1 ≤ m)
            have h2 := s0rCyJ_le_rem cyStep (by omega : 1 ≤ m)
            unfold s0rCyM at h1; unfold s0rCyJ at h2; omega
          refine ⟨sf, ((((GuardedRunsLe.of_exact rpre).thenDo rP).thenDo (GuardedRunsLe.of_exact rq6)).thenDo rw).mono hcy28 hcy28,
            hpcf,
            fun ad had hn => by
              rw [hmw.rdW_eq had (fun h => hn (Or.inr h))]; have : rdW q6 ad = rdW sP ad := by unfold rdW MachineState.getMem; rw [hmq6]
              rw [this, hmP.rdW_eq had (fun h => hn (Or.inl (step0InnerMod_in_ab (Or.inl h))))]; unfold rdW MachineState.getMem; rw [hmq5_O],
            hcsf, hpost⟩
        · have hm29 : 29 ≤ m := by omega
          obtain ⟨p4, rp4, hpp4, hmp4, hrp4⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpp3) hpp3
            (by rw [hrp3 .x23 (by decide), hrp2 .x23, hrp1 .x23 (by decide), h23O, h5_p3, bv64_toNat_eq (by omega), show (signExtend12 (29 : BitVec 12)).toNat = 29 by decide]; omega)
            (s8m_pcAt_br myBase (fromIdx := 24) (toIdx := 31) (by decide) (by decide))
          obtain ⟨p5, rp5, hpp5, hmp5, h5_p5, hrp5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpp4) hpp4 (by decide)
          by_cases hm39 : m ≤ 39
          · obtain ⟨p6, rp6, hpp6, hmp6, hrp6⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpp5) hpp5
              (by rw [hrp5 .x23 (by decide), hrp4 .x23, hrp3 .x23 (by decide), hrp2 .x23, hrp1 .x23 (by decide), h23O, h5_p5, bv64_toNat_eq (by omega), show (signExtend12 (40 : BitVec 12)).toNat = 40 by decide]; omega)
            obtain ⟨q1, rq1, hpq1, hmq1, hx10_1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpp6) hpp6 (by decide)
            obtain ⟨q2, rq2, hpq2, hmq2, hx11_2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpq1) hpq1 (by decide)
            obtain ⟨q3, rq3, hpq3, hmq3, hx12_3, hrq3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpq2) hpq2 (by decide)
            obtain ⟨q4, rq4, hpq4, hmq4, hx13_4, hrq4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpq3) hpq3 (by decide)
            obtain ⟨q5, rq5, hpq5, hmq5, hx14_5, hrq5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpq4) hpq4 (by decide)
            obtain ⟨q6, rq6, hpq6, hmq6, hx1_6, hrq6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpq5) hpq5
              (pcAt_jl_small (by omega) (by have := hR.hbUVec28; omega)) (by decide)
            have hmq6_O : q6.mem = sO.mem := hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans (hmq1.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1))))))))))
            have hcs_q6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → q6.getReg r = sO.getReg r := fun r hr h1 =>
              (hrq6 r h1).trans ((hrq5 r (s0r_cs_ne hr).2.2.2.2.2.2.2.1).trans ((hrq4 r (s0r_cs_ne hr).2.2.2.2.2.2.1).trans ((hrq3 r (s0r_cs_ne hr).2.2.2.2.2.1).trans
                ((hrq2 r (s0r_cs_ne hr).2.2.2.2.1).trans ((hrq1 r (s0r_cs_ne hr).2.2.2.1).trans ((hrp6 r).trans ((hrp5 r (s0r_cs_ne hr).1).trans
                  ((hrp4 r).trans ((hrp3 r (s0r_cs_ne hr).1).trans ((hrp2 r).trans (hrp1 r (s0r_cs_ne hr).1)))))))))))
            obtain ⟨sU, rU, hpU, hmU, hcsU, hWinU⟩ := (C.small39 m hm29 hm39).run q6 (myBase + 39) (ret_lt_pow64_of_small (by omega)) hpq6
              hx1_6
              ⟨by rw [hrq6 .x10 (by decide), hrq5 .x10 (by decide), hrq4 .x10 (by decide), hrq3 .x10 (by decide), hrq2 .x10 (by decide), hx10_1,
                      hrp6 .x19, hrp5 .x19 (by decide), hrp4 .x19, hrp3 .x19 (by decide), hrp2 .x19, hrp1 .x19 (by decide), h19O],
               by rw [hrq6 .x11 (by decide), hrq5 .x11 (by decide), hrq4 .x11 (by decide), hrq3 .x11 (by decide), hx11_2, hrq1 .x20 (by decide),
                      hrp6 .x20, hrp5 .x20 (by decide), hrp4 .x20, hrp3 .x20 (by decide), hrp2 .x20, hrp1 .x20 (by decide), h20O],
               by rw [hrq6 .x12 (by decide), hrq5 .x12 (by decide), hrq4 .x12 (by decide), hx12_3]; decide,
               by rw [hrq6 .x13 (by decide), hrq5 .x13 (by decide), hx13_4, hrq3 .x23 (by decide), hrq2 .x23 (by decide), hrq1 .x23 (by decide),
                      hrp6 .x23, hrp5 .x23 (by decide), hrp4 .x23, hrp3 .x23 (by decide), hrp2 .x23, hrp1 .x23 (by decide), h23O],
               by rw [hrq6 .x14 (by decide), hx14_5]; decide⟩
              (C.hO_mem m sO q6 hmq6_O.symm hInvO)
            obtain ⟨q7, rq7, hpq7, hmq7, hrq7⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpU) hpU
              (s8m_pcAt_jl myBase (fromIdx := 39) (toIdx := 115) (by decide) (by decide))
            have hcs_q7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → q7.getReg r = sO.getReg r := fun r hr h1 => (hrq7 r).trans ((hcsU r hr).trans (hcs_q6 r hr h1))
            obtain ⟨sf, rw, hpcf, hmw, hcsf, hpost⟩ := step0Run_win_epi hslice hR hmy mem hout hdisj_out hk1 hk65 hret C.hW_mem (C.hW_out outPtr hdisj_out)
              hpq7 hra ((hcs_q7 .x18 (by decide) (by decide)).trans h18O) ((hcs_q7 .x19 (by decide) (by decide)).trans h19O)
              ((hcs_q7 .x20 (by decide) (by decide)).trans h20O) ((hcs_q7 .x22 (by decide) (by decide)).trans h22O)
              (fun i hi => by have : rdW q7 (sb + OFF_S0_STK + 584 + 8 * i) = rdW sU (sb + OFF_S0_STK + 584 + 8 * i) := by unfold rdW MachineState.getMem; rw [hmq7]
                              rw [this, hmU.rdW_eq (by unfold OFF_S0_STK REGION_AB_BYTES at *; omega) (by unfold S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX; omega)]
                              unfold rdW MachineState.getMem; rw [hmq6_O]; exact hsaveO i hi)
              (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hcs_q7 r hr h1).trans (hcsO r hr h1 h18 h19 h20 h21 h22 h23 h24 h25))
              (C.hW_mem sU q7 hmq7.symm hWinU)
            have rpre := ((((((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6
            have hcy39 : 12 + cyStep m + 1 + 600 ≤ s0rCyOut cyStep m := by
              have h1 := s0rCyM_le_out cyStep (by omega : 1 ≤ m)
              have h2 := s0rCyJ_le_rem cyStep (by omega : 1 ≤ m)
              unfold s0rCyM at h1; unfold s0rCyJ at h2; omega
            refine ⟨sf, ((((GuardedRunsLe.of_exact rpre).thenDo rU).thenDo (GuardedRunsLe.of_exact rq7)).thenDo rw).mono hcy39 hcy39,
              hpcf,
              fun ad had hn => by
                rw [hmw.rdW_eq had (fun h => hn (Or.inr h))]; have : rdW q7 ad = rdW sU ad := by unfold rdW MachineState.getMem; rw [hmq7]
                rw [this, hmU.rdW_eq had (fun h => hn (Or.inl (step0InnerMod_in_ab (Or.inl h))))]; unfold rdW MachineState.getMem; rw [hmq6_O],
              hcsf, hpost⟩
          · have hm40 : 40 ≤ m := by omega
            obtain ⟨p6, rp6, hpp6, hmp6, hrp6⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpp5) hpp5
              (by rw [hrp5 .x23 (by decide), hrp4 .x23, hrp3 .x23 (by decide), hrp2 .x23, hrp1 .x23 (by decide), h23O, h5_p5, bv64_toNat_eq (by omega), show (signExtend12 (40 : BitVec 12)).toNat = 40 by decide]; omega)
              (s8m_pcAt_br myBase (fromIdx := 32) (toIdx := 40) (by decide) (by decide))
            obtain ⟨p7, rp7, hpp7, hmp7, h24_7, hrp7⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpp6) hpp6 (by decide)
            have hmp7_O : p7.mem = sO.mem := hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))))
            have hcs_p7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → p7.getReg r = sO.getReg r := fun r hr _ h24 =>
              (hrp7 r h24).trans ((hrp6 r).trans ((hrp5 r (s0r_cs_ne hr).1).trans ((hrp4 r).trans ((hrp3 r (s0r_cs_ne hr).1).trans ((hrp2 r).trans (hrp1 r (s0r_cs_ne hr).1))))))
            have hrem_loop : ∀ rem ≤ m, ∀ sJ : State,
                sJ.pc = pcAt (myBase + 41) →
                sJ.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) →
                sJ.getReg .x19 = BitVec.ofNat 64 sb → sJ.getReg .x20 = BitVec.ofNat 64 k →
                sJ.getReg .x22 = BitVec.ofNat 64 outPtr → sJ.getReg .x23 = BitVec.ofNat 64 m →
                sJ.getReg .x24 = BitVec.ofNat 64 (m - rem) →
                (∀ i < 9, rdW sJ (sb + OFF_S0_STK + 584 + 8 * i) =
                  match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                               | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                               | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25) →
                (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
                  r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → sJ.getReg r = s0.getReg r) →
                C.JInv m (m - rem) sJ →
                ∃ sf : State, GuardedRunsLe regions image sJ sf (s0rCyRem cyStep rem + s0rCyOut cyStep (m - 1) + 1150000) (s0rCyRem cyStep rem + s0rCyOut cyStep (m - 1) + 1150000) ∧
                  sf.pc = pcAt ret ∧
                  MemExcept sJ sf (Step0RunMod sb outPtr k) ∧
                  (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
                  Step0RunPost sb outPtr k WinPred HandoffPred sf := by
              intro rem
              induction rem with
              | zero =>
                intro _ sJ hpJ h18J h19J h20J h22J h23J h24J hsaveJ hcsJ hInvJ
                rw [Nat.sub_zero] at h24J hInvJ
                obtain ⟨e0, re0, hpe0, hme0, hre0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpJ) hpJ
                  (by rw [h24J, h23J]) (s8m_pcAt_br myBase (fromIdx := 41) (toIdx := 97) (by decide) (by decide))
                obtain ⟨hH, hDp, hTlt, hlo, hhi⟩ := C.j_handoff m hm40 hmk sJ hInvJ
                have hDe0 : ∀ i, getU e0 (dEntryAddr sb i) 14 = getU sJ (dEntryAddr sb i) 14 := fun i =>
                  getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme0]
                have hTe0 : certifiedTSq m 384 (fun i => getU e0 (dEntryAddr sb i) 14) = certifiedTSq m 384 (fun i => getU sJ (dEntryAddr sb i) 14) :=
                  s0r_certifiedTSq_congr fun i _ => hDe0 i
                have hSe0 : ∑ i ∈ Finset.range m, log2Fp32 (getU e0 (dEntryAddr sb i) 14) = ∑ i ∈ Finset.range m, log2Fp32 (getU sJ (dEntryAddr sb i) 14) :=
                  Finset.sum_congr rfl fun i _ => by rw [hDe0 i]
                obtain ⟨sf, rH, hpcf, hmH, hcsf, hpost⟩ := step0Run_handoff_epi hslice hR hmy mem hm40 hmk hk65 hret (C.hH_mem m) (C.hH_post m)
                  (fun i hi => (hDe0 i).symm ▸ hDp i hi)
                  (hTe0.symm ▸ hTlt) (hSe0.symm ▸ hlo) (hSe0.symm ▸ hhi)
                  hpe0 hra ((hre0 .x18).trans h18J) ((hre0 .x19).trans h19J) ((hre0 .x20).trans h20J) ((hre0 .x23).trans h23J)
                  (fun i hi => by unfold rdW MachineState.getMem; rw [hme0]; exact hsaveJ i hi)
                  (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hre0 r).trans (hcsJ r hr h1 h18 h19 h20 h21 h22 h23 h24 h25))
                  (C.hH_mem m sJ e0 hme0.symm hH)
                refine ⟨sf, ((GuardedRunsLe.of_exact re0).thenDo rH).mono (by omega) (by omega), hpcf,
                  fun ad had hn => by rw [hmH.rdW_eq had (fun h => hn (Or.inl (step0InnerMod_in_ab h)))]; unfold rdW MachineState.getMem; rw [hme0],
                  hcsf, hpost⟩
              | succ d ih_rem =>
                intro hd sJ hpJ h18J h19J h20J h22J h23J h24J hsaveJ hcsJ hInvJ
                set j := m - (d + 1)
                have hjm : j < m := by omega
                have hrem_eq : m - j = d + 1 := by omega
                have hmd_eq : m - d = j + 1 := by omega
                obtain ⟨a0, ra0, hpa0, hma0, hra0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpJ) hpJ
                  (by rw [h24J, h23J, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hjm)
                obtain ⟨a1, ra1, hpa1, hma1, h25_1, hra1⟩ := step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpa0) hpa0 (by decide)
                obtain ⟨a2, ra2, hpa2, hma2, h5_2, hra2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpa1) hpa1 (by decide)
                have h25_rem : a2.getReg .x25 = BitVec.ofNat 64 (m - j) := by
                  rw [hra2 .x25 (by decide), h25_1, hra0 .x23, hra0 .x24, h23J, h24J]
                  exact s0rd_sub_ofNat_eq (by omega) (by omega)
                have hma2_J : a2.mem = sJ.mem := hma2.trans (hma1.trans hma0)
                have hcs_a2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → a2.getReg r = sJ.getReg r := fun r hr _ h25 =>
                  (hra2 r (s0r_cs_ne hr).1).trans ((hra1 r h25).trans (hra0 r))
                have hto_chol : ∃ sM : State, GuardedRunsLe regions image a2 sM (cyStep (m - j) + 12) (cyStep (m - j) + 12) ∧
                    sM.pc = pcAt (myBase + 59) ∧ MemExcept a2 sM (S8WorkMod sb 584) ∧
                    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → sM.getReg r = sJ.getReg r) ∧
                    C.JMid m j sM := by
                  by_cases hge29 : 29 ≤ m - j
                  · obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpa2) hpa2
                      (by rw [h25_rem, h5_2, bv64_toNat_eq (by omega), show (signExtend12 (29 : BitVec 12)).toNat = 29 by decide]; omega)
                    obtain ⟨b1, rb1, hpb1, hmb1, hx10_1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpb0) hpb0 (by decide)
                    obtain ⟨b2, rb2, hpb2, hmb2, hx11_2, hrb2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpb1) hpb1 (by decide)
                    obtain ⟨b3, rb3, hpb3, hmb3, hx12_3, hrb3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpb2) hpb2 (by decide)
                    obtain ⟨b4, rb4, hpb4, hmb4, hx13_4, hrb4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpb3) hpb3 (by decide)
                    obtain ⟨b5, rb5, hpb5, hmb5, hx14_5, hrb5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 49) (hfl 49 (by decide)) hpb4) hpb4 (by decide)
                    obtain ⟨b6, rb6, hpb6, hmb6, hx1_6, hrb6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 50) (hfl 50 (by decide)) hpb5) hpb5
                      (pcAt_jl_small (by omega) (by have := hR.hbUVec28; omega)) (by decide)
                    have hmb6_a2 : b6.mem = a2.mem := hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmb0)))))
                    have hcs_b6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → b6.getReg r = sJ.getReg r := fun r hr h1 h25 =>
                      (hrb6 r h1).trans ((hrb5 r (s0r_cs_ne hr).2.2.2.2.2.2.2.1).trans ((hrb4 r (s0r_cs_ne hr).2.2.2.2.2.2.1).trans
                        ((hrb3 r (s0r_cs_ne hr).2.2.2.2.2.1).trans ((hrb2 r (s0r_cs_ne hr).2.2.2.2.1).trans ((hrb1 r (s0r_cs_ne hr).2.2.2.1).trans ((hrb0 r).trans (hcs_a2 r hr h1 h25)))))))
                    obtain ⟨sU, rU, hpU, hmU, hcsU, hMid⟩ := (C.j_uvec28 m j hm40 hmk hjm hge29).run b6 (myBase + 51) (ret_lt_pow64_of_small (by omega)) hpb6
                      hx1_6
                      ⟨by rw [hrb6 .x10 (by decide), hrb5 .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_1, hrb0 .x19, hcs_a2 .x19 (by decide) (by decide) (by decide), h19J],
                       by rw [hrb6 .x11 (by decide), hrb5 .x11 (by decide), hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_2, hrb1 .x20 (by decide), hrb0 .x20, hcs_a2 .x20 (by decide) (by decide) (by decide), h20J],
                       by rw [hrb6 .x12 (by decide), hrb5 .x12 (by decide), hrb4 .x12 (by decide), hx12_3, hrb2 .x24 (by decide), hrb1 .x24 (by decide), hrb0 .x24, hcs_a2 .x24 (by decide) (by decide) (by decide), h24J],
                       by rw [hrb6 .x13 (by decide), hrb5 .x13 (by decide), hx13_4, hrb3 .x25 (by decide), hrb2 .x25 (by decide), hrb1 .x25 (by decide), hrb0 .x25, h25_rem],
                       by rw [hrb6 .x14 (by decide), hx14_5]; decide⟩
                      (C.hJ_mem m j sJ b6 (hmb6_a2.trans hma2_J).symm hInvJ)
                    obtain ⟨b7, rb7, hpb7, hmb7, hrb7⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 51) (hfl 51 (by decide)) hpU) hpU
                      (s8m_pcAt_jl myBase (fromIdx := 51) (toIdx := 59) (by decide) (by decide))
                    have rpre := (((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6
                    refine ⟨b7, (((GuardedRunsLe.of_exact rpre).thenDo rU).thenDo (GuardedRunsLe.of_exact rb7)).mono (by omega) (by omega), hpb7,
                      fun ad had hn => by have : rdW b7 ad = rdW sU ad := by unfold rdW MachineState.getMem; rw [hmb7]
                                          rw [this, hmU.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hmb6_a2],
                      fun r hr h1 h25 => (hrb7 r).trans ((hcsU r hr).trans (hcs_b6 r hr h1 h25)),
                      (C.j_uvec28 m j hm40 hmk hjm hge29).q_mem sU b7 hmb7.symm hMid⟩
                  · obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpa2) hpa2
                      (by rw [h25_rem, h5_2, bv64_toNat_eq (by omega), show (signExtend12 (29 : BitVec 12)).toNat = 29 by decide]; omega)
                      (s8m_pcAt_br myBase (fromIdx := 44) (toIdx := 52) (by decide) (by decide))
                    obtain ⟨b1, rb1, hpb1, hmb1, h5_b1, hrb1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 52) (hfl 52 (by decide)) hpb0) hpb0 (by decide)
                    by_cases hge2 : 2 ≤ m - j
                    · obtain ⟨b2, rb2, hpb2, hmb2, hrb2⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 53) (hfl 53 (by decide)) hpb1) hpb1
                        (by rw [hrb1 .x25 (by decide), hrb0 .x25, h25_rem, h5_b1, bv64_toNat_eq (by omega), show (signExtend12 (2 : BitVec 12)).toNat = 2 by decide]; omega)
                      obtain ⟨c1, rc1, hpc1, hmc1, hx10_1, hrc1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 54) (hfl 54 (by decide)) hpb2) hpb2 (by decide)
                      obtain ⟨c2, rc2, hpc2, hmc2, hx11_2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 55) (hfl 55 (by decide)) hpc1) hpc1 (by decide)
                      obtain ⟨c3, rc3, hpc3, hmc3, hx12_3, hrc3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 56) (hfl 56 (by decide)) hpc2) hpc2 (by decide)
                      obtain ⟨c4, rc4, hpc4, hmc4, hx13_4, hrc4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 57) (hfl 57 (by decide)) hpc3) hpc3 (by decide)
                      obtain ⟨c5, rc5, hpc5, hmc5, hx1_5, hrc5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 58) (hfl 58 (by decide)) hpc4) hpc4
                        (pcAt_jl_small (by omega) (by have := hR.hT.hbS8Prim; omega)) (by decide)
                      have hmc5_a2 : c5.mem = a2.mem := hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans (hmb2.trans (hmb1.trans hmb0))))))
                      have hcs_c5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → c5.getReg r = sJ.getReg r := fun r hr h1 h25 =>
                        (hrc5 r h1).trans ((hrc4 r (s0r_cs_ne hr).2.2.2.2.2.2.1).trans ((hrc3 r (s0r_cs_ne hr).2.2.2.2.2.1).trans
                          ((hrc2 r (s0r_cs_ne hr).2.2.2.2.1).trans ((hrc1 r (s0r_cs_ne hr).2.2.2.1).trans ((hrb2 r).trans ((hrb1 r (s0r_cs_ne hr).1).trans ((hrb0 r).trans (hcs_a2 r hr h1 h25))))))))
                      obtain ⟨sP, rP, hpP, hmP, hcsP, hMid⟩ := (C.j_s8p28 m j hm40 hmk hjm hge2 (by omega)).run c5 (myBase + 59) (ret_lt_pow64_of_small (by omega)) hpc5
                        hx1_5
                        ⟨by rw [hrc5 .x10 (by decide), hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_1, hrb2 .x19, hrb1 .x19 (by decide), hrb0 .x19, hcs_a2 .x19 (by decide) (by decide) (by decide), h19J],
                         by rw [hrc5 .x11 (by decide), hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_2, hrc1 .x20 (by decide), hrb2 .x20, hrb1 .x20 (by decide), hrb0 .x20, hcs_a2 .x20 (by decide) (by decide) (by decide), h20J],
                         by rw [hrc5 .x12 (by decide), hrc4 .x12 (by decide), hx12_3, hrc2 .x24 (by decide), hrc1 .x24 (by decide), hrb2 .x24, hrb1 .x24 (by decide), hrb0 .x24, hcs_a2 .x24 (by decide) (by decide) (by decide), h24J],
                         by rw [hrc5 .x13 (by decide), hx13_4, hrc3 .x25 (by decide), hrc2 .x25 (by decide), hrc1 .x25 (by decide), hrb2 .x25, hrb1 .x25 (by decide), hrb0 .x25, h25_rem]⟩
                        (C.hJ_mem m j sJ c5 (hmc5_a2.trans hma2_J).symm hInvJ)
                      have rpre := ((((((rb0.thenDo rb1).thenDo rb2).thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5
                      refine ⟨sP, ((GuardedRunsLe.of_exact rpre).thenDo rP).mono (by omega) (by omega), hpP,
                        fun ad had hn => by rw [hmP.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hmc5_a2],
                        fun r hr h1 h25 => (hcsP r hr).trans (hcs_c5 r hr h1 h25), hMid⟩
                    · obtain ⟨b2, rb2, hpb2, hmb2, hrb2⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 53) (hfl 53 (by decide)) hpb1) hpb1
                        (by rw [hrb1 .x25 (by decide), hrb0 .x25, h25_rem, h5_b1, bv64_toNat_eq (by omega), show (signExtend12 (2 : BitVec 12)).toNat = 2 by decide]; omega)
                        (s8m_pcAt_br myBase (fromIdx := 53) (toIdx := 59) (by decide) (by decide))
                      have hmb2_a2 : b2.mem = a2.mem := hmb2.trans (hmb1.trans hmb0)
                      refine ⟨b2, (GuardedRunsLe.of_exact ((rb0.thenDo rb1).thenDo rb2)).mono (by omega) (by omega), hpb2,
                        fun ad _ _ => by unfold rdW MachineState.getMem; rw [hmb2_a2],
                        fun r hr h1 h25 => (hrb2 r).trans ((hrb1 r (s0r_cs_ne hr).1).trans ((hrb0 r).trans (hcs_a2 r hr h1 h25))),
                        C.j_rem1 m j hm40 hmk hjm (by omega) b2 (C.hJ_mem m j sJ b2 (hmb2_a2.trans hma2_J).symm hInvJ)⟩
                obtain ⟨sM, rM, hpM, hmM, hcsM, hMidM⟩ := hto_chol
                obtain ⟨l1, rl1, hpl1, hml1, hx10_l1, hrl1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 59) (hfl 59 (by decide)) hpM) hpM (by decide)
                obtain ⟨l2, rl2, hpl2, hml2, hx11_l2, hrl2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 60) (hfl 60 (by decide)) hpl1) hpl1 (by decide)
                obtain ⟨l3, rl3, hpl3, hml3, hx12_l3, hrl3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 61) (hfl 61 (by decide)) hpl2) hpl2 (by decide)
                obtain ⟨l4, rl4, hpl4, hml4, hx13_l4, hrl4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 62) (hfl 62 (by decide)) hpl3) hpl3 (by decide)
                obtain ⟨l5, rl5, hpl5, hml5, hx14_l5, hrl5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 63) (hfl 63 (by decide)) hpl4) hpl4 (by decide)
                obtain ⟨l6, rl6, hpl6, hml6, hx15_l6, hrl6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 64) (hfl 64 (by decide)) hpl5) hpl5 (by decide)
                obtain ⟨l7, rl7, hpl7, hml7, hx1_l7, hrl7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 65) (hfl 65 (by decide)) hpl6) hpl6
                  (pcAt_jl_small (by omega) (by have := hR.hT.hU.hM.hbLLL; omega)) (by decide)
                have hml7_M : l7.mem = sM.mem := hml7.trans (hml6.trans (hml5.trans (hml4.trans (hml3.trans (hml2.trans hml1)))))
                have hcs_l7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → l7.getReg r = sJ.getReg r := fun r hr h1 h25 =>
                  (hrl7 r h1).trans ((hrl6 r (s0r_cs_ne hr).2.2.2.2.2.2.2.2.1).trans ((hrl5 r (s0r_cs_ne hr).2.2.2.2.2.2.2.1).trans
                    ((hrl4 r (s0r_cs_ne hr).2.2.2.2.2.2.1).trans ((hrl3 r (s0r_cs_ne hr).2.2.2.2.2.1).trans
                      ((hrl2 r (s0r_cs_ne hr).2.2.2.2.1).trans ((hrl1 r (s0r_cs_ne hr).2.2.2.1).trans (hcsM r hr h1 h25)))))))
                obtain ⟨sL', rL', hpL', hmL', hcsL', hLLLM⟩ := (C.j_postLLL m j hm40 hmk hjm).run l7 (myBase + 66) (ret_lt_pow64_of_small (by omega)) hpl7
                  hx1_l7
                  ⟨by rw [hrl7 .x10 (by decide), hrl6 .x10 (by decide), hrl5 .x10 (by decide), hrl4 .x10 (by decide), hrl3 .x10 (by decide), hrl2 .x10 (by decide), hx10_l1, hcsM .x19 (by decide) (by decide) (by decide), h19J],
                   by rw [hrl7 .x11 (by decide), hrl6 .x11 (by decide), hrl5 .x11 (by decide), hrl4 .x11 (by decide), hrl3 .x11 (by decide), hx11_l2, hrl1 .x20 (by decide), hcsM .x20 (by decide) (by decide) (by decide), h20J],
                   by rw [hrl7 .x12 (by decide), hrl6 .x12 (by decide), hrl5 .x12 (by decide), hrl4 .x12 (by decide), hx12_l3]; decide,
                   by rw [hrl7 .x13 (by decide), hrl6 .x13 (by decide), hrl5 .x13 (by decide), hx13_l4, hrl3 .x23 (by decide), hrl2 .x23 (by decide), hrl1 .x23 (by decide), hcsM .x23 (by decide) (by decide) (by decide), h23J],
                   by rw [hrl7 .x14 (by decide), hrl6 .x14 (by decide), hx14_l5]; decide,
                   by rw [hrl7 .x15 (by decide), hx15_l6]; decide⟩
                  (C.hM_mem m j sM l7 hml7_M.symm hMidM)
                have hcsL'' : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → sL'.getReg r = sJ.getReg r := fun r hr h1 h25 =>
                  (hcsL' r hr).trans (hcs_l7 r hr h1 h25)
                obtain ⟨c1, rc1, hpc1, hmc1, hx10_1, hrc1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 66) (hfl 66 (by decide)) hpL') hpL' (by decide)
                obtain ⟨c2, rc2, hpc2, hmc2, hx11_2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 67) (hfl 67 (by decide)) hpc1) hpc1 (by decide)
                obtain ⟨c3, rc3, hpc3, hmc3, hx12_3, hrc3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 68) (hfl 68 (by decide)) hpc2) hpc2 (by decide)
                obtain ⟨c4, rc4, hpc4, hmc4, hx13_4, hrc4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 69) (hfl 69 (by decide)) hpc3) hpc3 (by decide)
                obtain ⟨c5, rc5, hpc5, hmc5, hx1_5, hrc5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 70) (hfl 70 (by decide)) hpc4) hpc4
                  (pcAt_jl_small (by omega) (by have := hR.hbCholRef; omega)) (by decide)
                have hmc5_L : c5.mem = sL'.mem := hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1)))
                have hcs_c5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → c5.getReg r = sJ.getReg r := fun r hr h1 h25 =>
                  (hrc5 r h1).trans ((hrc4 r (s0r_cs_ne hr).2.2.2.2.2.2.1).trans ((hrc3 r (s0r_cs_ne hr).2.2.2.2.2.1).trans
                    ((hrc2 r (s0r_cs_ne hr).2.2.2.2.1).trans ((hrc1 r (s0r_cs_ne hr).2.2.2.1).trans (hcsL'' r hr h1 h25)))))
                obtain ⟨sC, rC, hpC, hmC, hcsC, ⟨hDpC, hJ0C, hJnzC⟩⟩ := (C.j_chol m j hm40 hmk hjm).run c5 (myBase + 71) (ret_lt_pow64_of_small (by omega)) hpc5
                  hx1_5
                  ⟨by rw [hrc5 .x10 (by decide), hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_1, hcsL'' .x19 (by decide) (by decide) (by decide), h19J],
                   by rw [hrc5 .x11 (by decide), hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_2, hrc1 .x20 (by decide), hcsL'' .x20 (by decide) (by decide) (by decide), h20J],
                   by rw [hrc5 .x12 (by decide), hrc4 .x12 (by decide), hx12_3]; decide,
                   by rw [hrc5 .x13 (by decide), hx13_4, hrc3 .x23 (by decide), hrc2 .x23 (by decide), hrc1 .x23 (by decide), hcsL'' .x23 (by decide) (by decide) (by decide), h23J]⟩
                  (C.hL_mem m j sL' c5 hmc5_L.symm hLLLM)
                have hcsC' : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → sC.getReg r = sJ.getReg r := fun r hr h1 h25 =>
                  (hcsC r hr).trans (hcs_c5 r hr h1 h25)
                have hmem_sC_sJ : MemExcept sJ sC (S8WorkMod sb 584) := fun ad had hn => by
                  rw [hmC.rdW_eq had hn]; have : rdW c5 ad = rdW sL' ad := by unfold rdW MachineState.getMem; rw [hmc5_L]
                  rw [this, hmL'.rdW_eq had hn]; have : rdW l7 ad = rdW sM ad := by unfold rdW MachineState.getMem; rw [hml7_M]
                  rw [this, hmM.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hma2_J]
                have hsave_sC : ∀ i < 9, rdW sC (sb + OFF_S0_STK + 584 + 8 * i) =
                    match i with | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19
                                 | 3 => s0.getReg .x20 | 4 => s0.getReg .x21 | 5 => s0.getReg .x22
                                 | 6 => s0.getReg .x23 | 7 => s0.getReg .x24 | _ => s0.getReg .x25 := fun i hi => by
                  rw [hmem_sC_sJ.rdW_eq (by unfold OFF_S0_STK REGION_AB_BYTES at *; omega) (by unfold S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX; omega)]
                  exact hsaveJ i hi
                have rpre_L := (((GuardedRunsLe.of_exact ((ra0.thenDo ra1).thenDo ra2)).thenDo rM).thenDo
                  (GuardedRunsLe.of_exact ((((((rl1.thenDo rl2).thenDo rl3).thenDo rl4).thenDo rl5).thenDo rl6).thenDo rl7))).thenDo rL'
                have rpre_C := (rpre_L.thenDo
                  (GuardedRunsLe.of_exact ((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5))).thenDo rC
                have hDropCont : j + 1 < m → ∀ u2 : State,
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
                      Step0RunPost sb outPtr k WinPred HandoffPred sf :=
                  fun hjlt => ih (j + 1) hjlt (by omega) (by omega)
                have hNextCont : ∀ n2 : State,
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
                      Step0RunPost sb outPtr k WinPred HandoffPred sf :=
                  fun n2 hpn h18 h19 h20 h22 h23 h24 hsav hcs hI =>
                    ih_rem (by omega) n2 hpn h18 h19 h20 h22 h23 (hmd_eq ▸ h24) hsav hcs (hmd_eq ▸ hI)
                by_cases hj0 : j = 0
                · obtain ⟨hT_lt, hWinC, hDropC⟩ := hJ0C hj0
                  have hd_eq : m = d + 1 := by omega
                  obtain ⟨sf, rJ0, hpcf, hmJ0, hcsf, hpost⟩ := step0Run_j0_branch_disj hslice hR hmy mem hout hdisj_out hk1 hk65 hret hm40 hmk hd_eq C hra hpC
                    ((hcsC' .x18 (by decide) (by decide) (by decide)).trans h18J)
                    ((hcsC' .x19 (by decide) (by decide) (by decide)).trans h19J)
                    ((hcsC' .x20 (by decide) (by decide) (by decide)).trans h20J)
                    ((hcsC' .x22 (by decide) (by decide) (by decide)).trans h22J)
                    ((hcsC' .x23 (by decide) (by decide) (by decide)).trans h23J)
                    (hj0 ▸ (hcsC' .x24 (by decide) (by decide) (by decide)).trans h24J)
                    hsave_sC
                    (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hcsC' r hr h1 h25).trans (hcsJ r hr h1 h18 h19 h20 h21 h22 h23 h24 h25))
                    hDpC hT_lt hWinC (by simpa only [hj0, Nat.zero_add] using hDropC)
                    (fun sK hpK h18K h19K h20K h22K h23K h24K hsaveK hcsK hDpK hltK heqK =>
                      step0Run_chk_drop_disj hslice hR hmy mem hk65 hret hm40 hmk (by omega) (by omega) C hra hpK h18K h19K h20K h22K h23K h24K hsaveK hcsK hDpK hltK heqK
                        (hj0 ▸ hDropCont)
                        (hj0 ▸ hNextCont))
                  refine ⟨sf, (rpre_C.thenDo rJ0).mono (by rw [hrem_eq]; unfold s0rCyRem; rw [Finset.sum_range_succ]; unfold s0rCyJ; omega) (by rw [hrem_eq]; unfold s0rCyRem; rw [Finset.sum_range_succ]; unfold s0rCyJ; omega),
                    hpcf,
                    fun ad had hn => by
                      rw [hmJ0.rdW_eq had hn, hmem_sC_sJ.rdW_eq had (fun h => hn (Or.inl (step0InnerMod_in_ab (Or.inl h))))],
                    hcsf, hpost⟩
                · have hne0 : sC.getReg .x24 ≠ sC.getReg .x0 := by
                    rw [hcsC' .x24 (by decide) (by decide) (by decide), h24J, getReg_x0]
                    intro h; have h1 := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega)] at h1; exact hj0 h1
                  obtain ⟨z0, rz0, hpz0, hmz0, hrz0⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 71) (hfl 71 (by decide)) hpC) hpC
                    hne0 (s8m_pcAt_br myBase (fromIdx := 71) (toIdx := 86) (by decide) (by decide))
                  have hD_z0 : ∀ i < m, getU z0 (dEntryAddr sb i) 14 = getU sC (dEntryAddr sb i) 14 := fun i _ =>
                    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmz0]
                  obtain ⟨sf, rK, hpcf, hmK, hcsf, hpost⟩ := step0Run_chk_drop_disj hslice hR hmy mem hk65 hret hm40 hmk hjm hrem_eq C hra hpz0
                    ((hrz0 .x18).trans ((hcsC' .x18 (by decide) (by decide) (by decide)).trans h18J))
                    ((hrz0 .x19).trans ((hcsC' .x19 (by decide) (by decide) (by decide)).trans h19J))
                    ((hrz0 .x20).trans ((hcsC' .x20 (by decide) (by decide) (by decide)).trans h20J))
                    ((hrz0 .x22).trans ((hcsC' .x22 (by decide) (by decide) (by decide)).trans h22J))
                    ((hrz0 .x23).trans ((hcsC' .x23 (by decide) (by decide) (by decide)).trans h23J))
                    ((hrz0 .x24).trans ((hcsC' .x24 (by decide) (by decide) (by decide)).trans h24J))
                    (fun i hi => by unfold rdW MachineState.getMem; rw [hmz0]; exact hsave_sC i hi)
                    (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hrz0 r).trans ((hcsC' r hr h1 h25).trans (hcsJ r hr h1 h18 h19 h20 h21 h22 h23 h24 h25)))
                    (fun i hi => by rw [hD_z0 i hi]; exact hDpC i hi)
                    (fun hjlt => by
                      have hsp : ∑ i ∈ Finset.range (j + 1), log2Fp32 (getU z0 (dEntryAddr sb i) 14) = ∑ i ∈ Finset.range (j + 1), log2Fp32 (getU sC (dEntryAddr sb i) 14) :=
                        Finset.sum_congr rfl fun i hi => by rw [hD_z0 i (by have := Finset.mem_range.mp hi; omega)]
                      have hsf : ∑ i ∈ Finset.range m, log2Fp32 (getU z0 (dEntryAddr sb i) 14) = ∑ i ∈ Finset.range m, log2Fp32 (getU sC (dEntryAddr sb i) 14) :=
                        Finset.sum_congr rfl fun i hi => by rw [hD_z0 i (Finset.mem_range.mp hi)]
                      rw [hsp, hsf]
                      exact ⟨fun h => C.hO_mem (j + 1) sC z0 hmz0.symm (((hJnzC hj0).1 hjlt).1 h),
                             fun h => C.hJ_mem m (j + 1) sC z0 hmz0.symm (((hJnzC hj0).1 hjlt).2 h)⟩)
                    (fun hjeq => C.hJ_mem m (j + 1) sC z0 hmz0.symm ((hJnzC hj0).2 hjeq))
                    hDropCont hNextCont
                  refine ⟨sf, ((rpre_C.thenDo (GuardedRunsLe.of_exact rz0)).thenDo rK).mono (by rw [hrem_eq]; unfold s0rCyRem; rw [Finset.sum_range_succ]; unfold s0rCyJ; omega) (by rw [hrem_eq]; unfold s0rCyRem; rw [Finset.sum_range_succ]; unfold s0rCyJ; omega),
                    hpcf,
                    fun ad had hn => by
                      rw [hmK.rdW_eq had hn]; have : rdW z0 ad = rdW sC ad := by unfold rdW MachineState.getMem; rw [hmz0]
                      rw [this, hmem_sC_sJ.rdW_eq had (fun h => hn (Or.inl (step0InnerMod_in_ab (Or.inl h))))],
                    hcsf, hpost⟩
            obtain ⟨sf, rBig, hpcf, hmBig, hcsf, hpost⟩ := hrem_loop m le_rfl p7 hpp7
              ((hcs_p7 .x18 (by decide) (by decide) (by decide)).trans h18O)
              ((hcs_p7 .x19 (by decide) (by decide) (by decide)).trans h19O)
              ((hcs_p7 .x20 (by decide) (by decide) (by decide)).trans h20O)
              ((hcs_p7 .x22 (by decide) (by decide) (by decide)).trans h22O)
              ((hcs_p7 .x23 (by decide) (by decide) (by decide)).trans h23O)
              (by rw [Nat.sub_self, h24_7]; decide)
              (fun i hi => by unfold rdW MachineState.getMem; rw [hmp7_O]; exact hsaveO i hi)
              (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hcs_p7 r hr h1 h24).trans (hcsO r hr h1 h18 h19 h20 h21 h22 h23 h24 h25))
              (by rw [Nat.sub_self]; exact C.hJ_mem m 0 sO p7 hmp7_O.symm (C.j_start m hm40 hmk sO hInvO))
            have rinit7 := (((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7
            have hcy_big : 7 + (s0rCyRem cyStep m + s0rCyOut cyStep (m - 1) + 1150000) ≤ s0rCyOut cyStep m := by
              have h2 : s0rCyOut cyStep m = s0rCyOut cyStep (m - 1) + s0rCyM cyStep m := by
                unfold s0rCyOut; conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ, show m - 1 + 1 = m by omega]
              rw [h2]; unfold s0rCyM; omega
            refine ⟨sf, ((GuardedRunsLe.of_exact rinit7).thenDo rBig).mono hcy_big hcy_big, hpcf,
              fun ad had hn => by rw [hmBig.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hmp7_O],
              hcsf, hpost⟩
  obtain ⟨sf, rO, hpcf, hmO, hcsf, hpost⟩ := houter k hk1 le_rfl sL hpL
    ((hcsL_1 .x18 (by decide) (by decide)).trans h18_1)
    ((hcsL_1 .x19 (by decide) (by decide)).trans h19_1)
    ((hcsL_1 .x20 (by decide) (by decide)).trans h20_1)
    ((hcsL_1 .x22 (by decide) (by decide)).trans h22_1)
    ((hcsL_1 .x23 (by decide) (by decide)).trans h23_1)
    hsave_sL
    (fun r hr h1 h18 h19 h20 h21 h22 h23 h24 h25 => (hcsL_1 r hr h1).trans (hcs1 r hr h1 h18 h19 h20 h21 h22 h23 h24 h25))
    hOuter_sL
  have rinit := (GuardedRunsLe.of_exact (r1.thenDo (((rl1.thenDo rl2).thenDo rl3).thenDo rl4))).thenDo rL
  have hcy_fin : 17 + (1 + 1 + 1 + 1) + (15 * k * k + 15 * k + 10) + s0rCyOut cyStep k ≤ cyTot := by
    have h2 : k * k ≤ 65 * 65 := Nat.mul_le_mul hk65 hk65
    have h3 : 15 * k * k = 15 * (k * k) := Nat.mul_assoc 15 k k
    dsimp only [cyTot]; omega
  refine ⟨sf, (rinit.thenDo rO).mono hcy_fin hcy_fin, hpcf,
    fun ad had hn => by
      rw [hmO.rdW_eq had hn, hmL ad had (by
        have hkk : k * k ≤ 65 * 65 := Nat.mul_le_mul hk65 hk65
        by_contra h; apply hn; left; unfold InRange Step0.OFF_PB0 REGION_AB_BYTES at *; omega)]
      have : rdW l4 ad = rdW s1 ad := by unfold rdW MachineState.getMem; rw [hml4_1]
      rw [this, hm1.rdW_eq had (fun h => hn (Or.inl (by unfold InRange OFF_S0_STK at h; unfold InRange REGION_AB_BYTES; omega)))],
    hcsf, hpost⟩

end Submission.Tower
