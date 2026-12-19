import Submission.RiscvLLLInit
import Submission.RiscvLLLSizeSwap
import Submission.RiscvLLLSwap
import DeterministicCertificate

namespace HermiteSVP.LLL12

open Riscv RiscvCandidate RiscvZkvm.Rv64

-- ============================================================================
-- 1. Post-Lovász Full Size-Reduction Loop (`410..416` -> `137`)
-- ============================================================================

theorem sr_loop_spec {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {basis0 : Basis k} {st : LLLState k} {bstar mu}
    (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (gs : GSWitness basis0 st bstar mu)
    (m : Nat) (hm1 : 1 ≤ m) (hmk : m < k)
    (hred_lt : ∀ i : Fin k, i.val < m → ∀ j : Fin k, j < i → 2 * |st.lam i j| ≤ st.d (j.val + 1))
    (hlov_lt : ∀ i : Fin k, (hi : i.val + 1 < m) →
      DELTA_NUM * (st.d (i.val + 1)) ^ 2 ≤
        DELTA_DEN * (st.d i.val * st.d (i.val + 2) + (st.lam ⟨i.val + 1, by omega⟩ i) ^ 2))
    (hnorm_ne : ∀ i : Fin k, i.val ≠ m → normSqZ (st.B i) ≤ (2 : Int) ^ 506)
    (hred_last : 2 * |st.lam ⟨m, hmk⟩ ⟨m - 1, by omega⟩| ≤ st.d m)
    (hlov_m : DELTA_NUM * (st.d m) ^ 2 ≤
      DELTA_DEN * (st.d (m - 1) * st.d (m + 1) + (st.lam ⟨m, hmk⟩ ⟨m - 1, by omega⟩) ^ 2))
    (hmu_m : ∀ r : Fin k, r.val < m → |mu ⟨m, hmk⟩ r| ≤ (2 : ℚ) ^ (506 + (k - 1 - m)))
    {s : State} (hpc : s.pc = pcAt 410) (hc : CoreRegs s0 k outBase inBase s)
    (hx20 : s.getReg .x20 = word m)
    (hmat : StateMatchesLLL s0 k s st) :
    ∃ (st' : LLLState k) (s' : State),
      BoundedRuns regions RiscvArtifact.image s s' 13200000 13200000 ∧
      s'.pc = pcAt 137 ∧
      CoreRegs s0 k outBase inBase s' ∧
      s'.getReg .x20 = word (m + 1) ∧
      MemOnlyScratch s0 s s' ∧
      StateMatchesLLL s0 k s' st' ∧
      pot st' = pot st ∧
      LLLInv basis0 (m + 1) st' := by
  let m1 : Fin k := ⟨m, hmk⟩
  -- Inner loop at PC 411..414 -> 415, inducting on `rem ≤ m - 1`
  -- When `rem = 0`, `x22 = -1#64`; when `rem = j + 1`, `x22 = word j`.
  have hloop : ∀ (rem : Nat), rem ≤ m - 1 →
      ∀ {stC : LLLState k} {muC : Fin k → Fin k → ℚ} {sC : State},
        GSWitness basis0 stC bstar muC →
        (∀ i : Fin k, i.val < m → ∀ j : Fin k, j < i → 2 * |stC.lam i j| ≤ stC.d (j.val + 1)) →
        (∀ i : Fin k, (hi : i.val + 1 < m) →
          DELTA_NUM * (stC.d (i.val + 1)) ^ 2 ≤
            DELTA_DEN * (stC.d i.val * stC.d (i.val + 2) + (stC.lam ⟨i.val + 1, by omega⟩ i) ^ 2)) →
        (∀ i : Fin k, i.val ≠ m → normSqZ (stC.B i) ≤ (2 : Int) ^ 506) →
        (∀ r : Fin k, rem ≤ r.val → r.val < m → 2 * |stC.lam m1 r| ≤ stC.d (r.val + 1)) →
        (DELTA_NUM * (stC.d m) ^ 2 ≤
          DELTA_DEN * (stC.d (m - 1) * stC.d (m + 1) + (stC.lam m1 ⟨m - 1, by omega⟩) ^ 2)) →
        (∀ r : Fin k, r.val < m → |muC m1 r| ≤ (2 : ℚ) ^ (506 + (k - 1 - m) + (m - 1 - rem))) →
        sC.pc = pcAt 411 → CoreRegs s0 k outBase inBase sC → sC.getReg .x20 = word m →
        sC.getReg .x22 = (if rem = 0 then BitVec.ofInt 64 (-1) else word (rem - 1)) →
        StateMatchesLLL s0 k sC stC →
        ∃ (stF : LLLState k) (sF : State),
          BoundedRuns regions RiscvArtifact.image sC sF (1310010 * rem + 1) (1310010 * rem + 1) ∧
          sF.pc = pcAt 415 ∧ CoreRegs s0 k outBase inBase sF ∧ sF.getReg .x20 = word m ∧
          MemOnlyScratch s0 sC sF ∧ StateMatchesLLL s0 k sF stF ∧
          stF.d = stC.d ∧ LLLInv basis0 (m + 1) stF := by
    intro rem
    induction rem with
    | zero =>
      intro _ stC muC sC gsC hredC hlovC hnormC hredM_C hlovM_C _ hpcC hcC hx20C hx22C hmatC
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_blt (regions := regions) (tgtIdx := 415) hpcC (by decide) dec_411 (by decide)
      have hlt : BitVec.slt (sC.getReg .x22) (sC.getReg .x0) = true := by
        rw [hx22C, if_pos rfl, show sC.getReg .x0 = 0#64 from rfl]
        exact bv64_slt_neg_one_zero
      rw [if_pos hlt] at hpc1
      exact ⟨stC, s1, r1.mono (by omega) (by omega), hpc1, hcC.of_regEq hrg1, (hrg1 .x20).trans hx20C,
        MemOnlyScratch.of_memEq hme1, hmatC.of_memEq hme1, rfl,
        advance_m_inv hk12 gsC m hm1 hmk hredC hlovC hnormC (fun r hr => hredM_C r (Nat.zero_le _) hr) hlovM_C⟩
    | succ j ih =>
      intro hjm1 stC muC sC gsC hredC hlovC hnormC hredM_C hlovM_C hmuC hpcC hcC hx20C hx22C hmatC
      have hjk : j < k := by omega
      let jf : Fin k := ⟨j, hjk⟩
      have hlt_j : jf < m1 := by change j < m; omega
      have hx22_j : sC.getReg .x22 = word j := by simpa using hx22C
      -- 411: blt x22, x0, 415 (NOT taken since 0 ≤ j < 12)
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_blt (regions := regions) (tgtIdx := 415) hpcC (by decide) dec_411 (by decide)
      have hnot_lt : BitVec.slt (sC.getReg .x22) (sC.getReg .x0) = false := by
        rw [hx22_j, show sC.getReg .x0 = word 0 from rfl, bv64_slt_word_iff (by omega) (by decide)]
        simp
      rw [if_neg (by rw [hnot_lt]; decide)] at hpc1
      -- 412: jal x26, size_reduce [432]
      obtain ⟨s2, r2, hpc2, hu2⟩ := exec_jal (regions := regions) (tgtIdx := 432) hpc1 (by decide) dec_412 (by decide)
      have hc2 : CoreRegs s0 k outBase inBase s2 :=
        (hcC.of_regEq hrg1).of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx20_2 : s2.getReg .x20 = word m := by rw [hu2.get_ne (by decide), hrg1 .x20, hx20C]
      have hx22_2 : s2.getReg .x22 = word j := by rw [hu2.get_ne (by decide), hrg1 .x22, hx22_j]
      have hmem2 : ∀ a, s2.getMem a = sC.getMem a := fun a => by rw [hu2.2, hme1]
      -- size_reduce_spec at (m1, jf)
      let Bexp := 506 + (k - 1 - m) + (m - 1 - (j + 1))
      have hBexp : Bexp ≤ 516 := by dsimp only [Bexp]; omega
      obtain ⟨s3, rsr, hpc3, hc3, hx20_3, hx22_3, hmem3, hmat3, gs3, hrem3, hmu3⟩ :=
        size_reduce_spec hv hk12 (retIdx := 413) (by decide) gsC m1 jf hlt_j
          (fun r hr => hredC jf (by dsimp only [jf]; omega) r hr)
          (hnormC jf (by dsimp only [jf]; omega))
          Bexp hBexp (fun r hr => hmuC r hr)
          hpc2 hc2 hx20_2 hx22_2 (hu2.get_eq (by decide)) (hmatC.of_memEq hmem2)
      -- 413: addi x22, x22, -1; 414: jal x0, 411
      obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_413
      obtain ⟨s5, r5, hpc5, hu5⟩ := exec_jal (regions := regions) (tgtIdx := 411) hpc4 (by decide) dec_414 (by decide)
      have hc5 : CoreRegs s0 k outBase inBase s5 :=
        (hc3.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx20_5 : s5.getReg .x20 = word m := by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hx20_3]
      have hx22_5 : s5.getReg .x22 = (if j = 0 then BitVec.ofInt 64 (-1) else word (j - 1)) := by
        rw [hu5.get_ne (by decide), hu4.get_eq (by decide), hx22_3,
            show (4095#12 : BitVec 12) = BitVec.ofInt 12 (-1) from rfl]
        dsimp only [jf]
        by_cases hj0 : j = 0
        · rw [if_pos hj0, hj0]; exact word_zero_add_sext_neg_one
        · rw [if_neg hj0]; exact word_add_sext_neg_one (by omega)
      have hmem5_3 : ∀ a, s5.getMem a = s3.getMem a := fun a => by rw [hu5.2, hu4.2]
      have hmem_sC_s5 : MemOnlyScratch s0 sC s5 :=
        ((MemOnlyScratch.of_memEq hmem2).trans hmem3).trans (MemOnlyScratch.of_memEq hmem5_3)
      -- Recursive call on `j`
      have hBexp_eq : Bexp + 1 = 506 + (k - 1 - m) + (m - 1 - j) := by dsimp only [Bexp]; omega
      obtain ⟨stF, sF, rrest, hpcF, hcF, hx20F, hmemF, hmatF, hdF, hinvF⟩ :=
        ih (by omega) gs3
          (fun i hi r hr => by
            have him : i ≠ m1 := fun h => by subst h; dsimp only [m1] at hi; omega
            dsimp only; rw [if_neg (fun h => him h.1), if_neg (fun h => him h.1)]; exact hredC i hi r hr)
          (fun i hi => by
            have him : (⟨i.val + 1, by omega⟩ : Fin k) ≠ m1 := fun h => by
              have := congrArg Fin.val h; dsimp only [m1] at this; omega
            dsimp only; rw [if_neg (fun h => him h.1), if_neg (fun h => him h.1)]; exact hlovC i hi)
          (fun i hi => by
            have him : i ≠ m1 := fun h => by subst h; exact hi rfl
            dsimp only; simp only [if_neg him]; exact hnormC i hi)
          (fun r hr1 hr2 => by
            by_cases hrj : r = jf
            · subst hrj; exact hrem3
            · have hgt : j + 1 ≤ r.val := by
                have hne : r.val ≠ j := fun h => hrj (Fin.ext h)
                omega
              dsimp only
              rw [if_neg (fun h => hrj h.2), if_neg (by rintro ⟨_, h2⟩; change r.val < j at h2; omega)]
              exact hredM_C r hgt hr2)
          (by
            dsimp only
            have hne : (⟨m - 1, by omega⟩ : Fin k) ≠ jf := fun h => by
              have := congrArg Fin.val h; dsimp only [jf] at this; omega
            have hnotlt : ¬((⟨m - 1, by omega⟩ : Fin k) < jf) := by
              change ¬(m - 1 < j); omega
            rw [if_neg (fun h => hne h.2), if_neg (fun h => hnotlt h.2)]
            exact hlovM_C)
          (fun r hr => by rw [← hBexp_eq]; exact hmu3 r hr)
          hpc5 hc5 hx20_5 hx22_5 (hmat3.of_memEq hmem5_3)
      have rstep := r1.thenDo r2 |>.thenDo rsr |>.thenDo r4 |>.thenDo r5
      exact ⟨stF, sF, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hcF, hx20F,
        hmem_sC_s5.trans hmemF, hmatF, hdF, hinvF⟩
  -- Instruction 410: addi x22, x20, -2
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc (by decide) dec_410
  have hc1 : CoreRegs s0 k outBase inBase s1 :=
    hc.of_regUpdate hu1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx20_1 : s1.getReg .x20 = word m := by rw [hu1.get_ne (by decide), hx20]
  have hx22_1 : s1.getReg .x22 = (if m - 1 = 0 then BitVec.ofInt 64 (-1) else word (m - 1 - 1)) := by
    rw [hu1.get_eq (by decide), hx20, show (4094#12 : BitVec 12) = BitVec.ofInt 12 (-2) from rfl]
    by_cases hm_eq1 : m = 1
    · subst hm_eq1; simp only [Nat.sub_self, ↓reduceIte]; decide
    · have hm2 : 2 ≤ m := by omega
      rw [if_neg (by omega), word_add_sext_neg_two hm2]
      rfl
  obtain ⟨stF, s2, rlp, hpc2, hc2, hx20_2, hmem2, hmat2, hdF, hinvF⟩ :=
    hloop (m - 1) le_rfl gs hred_lt hlov_lt hnorm_ne
      (fun r hr1 hr2 => by
        have heq : r = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; dsimp only
        rw [show m - 1 + 1 = m by omega]
        exact hred_last)
      hlov_m (fun r hr => by simpa using hmu_m r hr)
      hpc1 hc1 hx20_1 hx22_1 (hmat.of_memEq hu1.2)
  -- Instructions 415..416: addi x20, x20, 1; jal x0, 137
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_415
  obtain ⟨s4, r4, hpc4, hu4⟩ := exec_jal (regions := regions) (tgtIdx := 137) hpc3 (by decide) dec_416 (by decide)
  have hc4 : CoreRegs s0 k outBase inBase s4 :=
    (hc2.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx20_4 : s4.getReg .x20 = word (m + 1) := by
    rw [hu4.get_ne (by decide), hu3.get_eq (by decide), hx20_2, word_add_sext_one]
  have hmem4_2 : ∀ a, s4.getMem a = s2.getMem a := fun a => by rw [hu4.2, hu3.2]
  have hpot_eq : pot stF = pot st := by unfold pot; rw [hdF]
  have rfull := r1.thenDo rlp |>.thenDo r3 |>.thenDo r4
  exact ⟨stF, s4, rfull.mono (by omega) (by omega), hpc4, hc4, hx20_4,
    ((MemOnlyScratch.of_memEq hu1.2).trans hmem2).trans (MemOnlyScratch.of_memEq hmem4_2),
    hmat2.of_memEq hmem4_2, hpot_eq, hinvF⟩

-- ============================================================================
-- 2. Main LLL Loop (`137` -> `417`)
-- ============================================================================

def lllBudget (k swaps m : Nat) : Nat :=
  39110000 * (MAX_SWAPS - swaps) + 14552000 * (k - m) + 10

theorem lll_loop_spec {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {basis0 : Basis k} (hv : ScratchValid s0 regions) (hk1 : 1 ≤ k) (hk12 : k ≤ 12) :
    ∀ (fuel : Nat) (swaps m : Nat) {st : LLLState k} {s : State},
      13 * (MAX_SWAPS - swaps) + (k - m) ≤ fuel →
      LLLInv basis0 m st →
      1000 ^ swaps * pot st ≤ 999 ^ swaps * 2 ^ 2772 →
      s.pc = pcAt 137 → CoreRegs s0 k outBase inBase s → s.getReg .x20 = word m →
      StateMatchesLLL s0 k s st →
      ∃ (stF : LLLState k) (sF : State),
        BoundedRuns regions RiscvArtifact.image s sF (lllBudget k swaps m) (lllBudget k swaps m) ∧
        sF.pc = pcAt 417 ∧ CoreRegs s0 k outBase inBase sF ∧
        MemOnlyScratch s0 s sF ∧ StateMatchesLLL s0 k sF stF ∧
        LLLInv basis0 k stF := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro swaps m st s hfuel hinv hpot_inv hpc hc hx20 hmat
    have hm1 : 1 ≤ m := hinv.hm_pos
    have hmk_le : m ≤ k := hinv.hm_le
    obtain ⟨bstar, mu, gs, hred_lt, hlov_lt, hnorm_ne, hmu_bound⟩ := hinv.exists_gs
    -- 137: bge x20, x9, lll_done [417]
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 417) hpc (by decide) dec_137 (by decide)
    by_cases hdone : m = k
    · -- Done: branch taken to 417
      have hge : BitVec.slt (s.getReg .x20) (s.getReg .x9) = false := by
        rw [hx20, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
      rw [if_pos hge] at hpc1
      subst hdone
      exact ⟨st, s1, r1.mono (by unfold lllBudget; omega) (by unfold lllBudget; omega), hpc1,
        hc.of_regEq hrg1, MemOnlyScratch.of_memEq hme1, hmat.of_memEq hme1, hinv⟩
    · -- Loop body: m < k
      have hmk : m < k := by omega
      have hlt : BitVec.slt (s.getReg .x20) (s.getReg .x9) = true := by
        rw [hx20, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [hmk]
      rw [if_neg (by rw [hlt]; decide)] at hpc1
      -- 138: addi x22, x20, -1; 139: jal x26, size_reduce [432]
      obtain ⟨s2, r2, hpc2, hu2⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_138
      obtain ⟨s3, r3, hpc3, hu3⟩ := exec_jal (regions := regions) (tgtIdx := 432) hpc2 (by decide) dec_139 (by decide)
      have hc3 : CoreRegs s0 k outBase inBase s3 :=
        ((hc.of_regEq hrg1).of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx20_3 : s3.getReg .x20 = word m := by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x20, hx20]
      have hx22_3 : s3.getReg .x22 = word (m - 1) := by
        rw [hu3.get_ne (by decide), hu2.get_eq (by decide), hrg1 .x20, hx20,
            show (4095#12 : BitVec 12) = BitVec.ofInt 12 (-1) from rfl, word_add_sext_neg_one hm1]
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hu3.2, hu2.2, hme1]
      let m1 : Fin k := ⟨m, hmk⟩
      let m0 : Fin k := ⟨m - 1, by omega⟩
      -- Call size_reduce(m, m - 1) returning to PC 140
      obtain ⟨s4, rsr, hpc4, hc4, hx20_4, _, hmem4, hmat4, gs4, hrem4, hmu4⟩ :=
        size_reduce_spec hv hk12 (retIdx := 140) (by decide) gs m1 m0 (by change m - 1 < m; omega)
          (fun r hr => hred_lt m0 (by dsimp only [m0]; omega) r hr)
          (hnorm_ne m0 (by dsimp only [m0]; omega))
          (505 + (k - 1 - m)) (by omega)
          (fun r hr => hmu_bound hmk r hr)
          hpc3 hc3 hx20_3 hx22_3 (hu3.get_eq (by decide)) (hmat.of_memEq hmem3)
      set st4 : LLLState k :=
        { B := fun i t => if i = m1 then st.B m1 t - ((2 * st.lam m1 m0 + st.d (m0.val + 1)) / (2 * st.d (m0.val + 1))) * st.B m0 t else st.B i t
          lam := fun i r =>
            if i = m1 ∧ r = m0 then st.lam m1 m0 - ((2 * st.lam m1 m0 + st.d (m0.val + 1)) / (2 * st.d (m0.val + 1))) * st.d (m0.val + 1)
            else if i = m1 ∧ r < m0 then st.lam m1 r - ((2 * st.lam m1 m0 + st.d (m0.val + 1)) / (2 * st.d (m0.val + 1))) * st.lam m0 r
            else st.lam i r
          d := st.d }
      have hrem4' : 2 * |st4.lam m1 m0| ≤ st4.d m := by
        have h := hrem4; dsimp only [m0] at h; rwa [show m - 1 + 1 = m by omega] at h
      -- Call lovasz_check(m) at PC 140
      obtain ⟨s5, rlov, hpc5, hc5, hx20_5, hmem5, hmat5, hT3_5⟩ :=
        lovasz_check_spec hv hk12 gs4 m hm1 hmk hrem4' hpc4 hc4 hx20_4 hmat4
      have hmem_s_s5 : MemOnlyScratch s0 s s5 :=
        ((MemOnlyScratch.of_memEq hmem3).trans hmem4).trans hmem5
      have hred4_lt : ∀ i : Fin k, i.val < m → ∀ j : Fin k, j < i → 2 * |st4.lam i j| ≤ st4.d (j.val + 1) := by
        intro i hi j hj
        have him : i ≠ m1 := fun h => by subst h; dsimp only [m1] at hi; omega
        dsimp only [st4]; rw [if_neg (fun h => him h.1), if_neg (fun h => him h.1)]
        exact hred_lt i hi j hj
      have hlov4_lt : ∀ i : Fin k, (hi : i.val + 1 < m) →
          DELTA_NUM * (st4.d (i.val + 1)) ^ 2 ≤
            DELTA_DEN * (st4.d i.val * st4.d (i.val + 2) + (st4.lam ⟨i.val + 1, by omega⟩ i) ^ 2) := by
        intro i hi
        have him : (⟨i.val + 1, by omega⟩ : Fin k) ≠ m1 := fun h => by
          have := congrArg Fin.val h; dsimp only [m1] at this; omega
        dsimp only [st4]; rw [if_neg (fun h => him h.1), if_neg (fun h => him h.1)]
        exact hlov_lt i hi
      have hnorm4_ne : ∀ i : Fin k, i.val ≠ m → normSqZ (st4.B i) ≤ (2 : Int) ^ 506 := by
        intro i hi
        have him : i ≠ m1 := fun h => by subst h; exact hi rfl
        dsimp only [st4]; simp only [if_neg him]; exact hnorm_ne i hi
      have hpot4 : pot st4 = pot st := rfl
      -- Branch on Lovász condition
      by_cases hfail : DELTA_DEN * (st4.d (m - 1) * st4.d (m + 1) + (st4.lam m1 m0) ^ 2) < DELTA_NUM * (st4.d m) ^ 2
      · -- Lovász FAILED -> swap_exec_spec at PC 225
        rw [if_pos hfail] at hpc5
        obtain ⟨st6, s6, rsw, hpc6, hc6, hx20_6, hmem6, hmat6, hpot_shrink, hinv6⟩ :=
          swap_exec_spec hv hk12 gs4 m hm1 hmk hred4_lt hlov4_lt hnorm4_ne hrem4'
            (fun j hj => by have h := hmu4 j hj; rwa [show 505 + (k - 1 - m) + 1 = 506 + (k - 1 - m) by omega] at h)
            hfail hpc5 hc5 hx20_5 hmat5 hT3_5
        -- Update potential invariant for `swaps + 1`
        have hpot_next : 1000 ^ (swaps + 1) * pot st6 ≤ 999 ^ (swaps + 1) * 2 ^ 2772 := by
          calc 1000 ^ (swaps + 1) * pot st6
              = 1000 ^ swaps * (1000 * pot st6) := by rw [pow_succ]; ring
            _ ≤ 1000 ^ swaps * (999 * pot st4) := Nat.mul_le_mul_left _ (le_of_lt hpot_shrink)
            _ = 999 * (1000 ^ swaps * pot st) := by rw [hpot4]; ring
            _ ≤ 999 * (999 ^ swaps * 2 ^ 2772) := Nat.mul_le_mul_left _ hpot_inv
            _ = 999 ^ (swaps + 1) * 2 ^ 2772 := by rw [pow_succ]; ring
        -- Prove `swaps < MAX_SWAPS` (otherwise `swaps ≥ MAX_SWAPS` contradicts `max_swaps_contradiction`)
        have hsw_lt : swaps < MAX_SWAPS := by
          by_contra hge
          have hge' : MAX_SWAPS ≤ swaps := by omega
          have hpot_ge1 : 1 ≤ pot st := (pot_pos_and_bound hk12 gs).1
          -- `1000 ^ swaps * pot st ≤ 999 ^ swaps * 2 ^ 2772` implies `1000 ^ MAX_SWAPS * pot st ≤ 999 ^ MAX_SWAPS * 2 ^ 2772`
          have hpow_le : 1000 ^ MAX_SWAPS * pot st ≤ 999 ^ MAX_SWAPS * 2 ^ 2772 := by
            have hmul : 1000 ^ (swaps - MAX_SWAPS) * (1000 ^ MAX_SWAPS * pot st) ≤
                999 ^ (swaps - MAX_SWAPS) * (999 ^ MAX_SWAPS * 2 ^ 2772) := by
              rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel hge']
              exact hpot_inv
            have h999_le : 999 ^ (swaps - MAX_SWAPS) ≤ 1000 ^ (swaps - MAX_SWAPS) :=
              Nat.pow_le_pow_left (by decide) _
            have hmul2 : 1000 ^ (swaps - MAX_SWAPS) * (1000 ^ MAX_SWAPS * pot st) ≤
                1000 ^ (swaps - MAX_SWAPS) * (999 ^ MAX_SWAPS * 2 ^ 2772) :=
              hmul.trans (Nat.mul_le_mul_right _ h999_le)
            exact Nat.le_of_mul_le_mul_left hmul2 (Nat.pow_pos (by decide))
          exact max_swaps_contradiction (pot st) hpot_ge1 hpow_le
        let m' := if m = 1 then 1 else m - 1
        have hfuel' : 13 * (MAX_SWAPS - (swaps + 1)) + (k - m') < fuel := by
          dsimp only [m']; split_ifs <;> omega
        obtain ⟨stF, sF, rrest, hpcF, hcF, hmemF, hmatF, hinvF⟩ :=
          ih _ hfuel' (swaps + 1) m' le_rfl hinv6 hpot_next hpc6 hc6 hx20_6 hmat6
        have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo rsr |>.thenDo rlov |>.thenDo rsw
        exact ⟨stF, sF, (rstep.thenDo rrest).mono
            (by unfold lllBudget; dsimp only [m']; split_ifs <;> omega)
            (by unfold lllBudget; dsimp only [m']; split_ifs <;> omega),
          hpcF, hcF, (hmem_s_s5.trans hmem6).trans hmemF, hmatF, hinvF⟩
      · -- Lovász OK -> sr_loop_spec at PC 410
        rw [if_neg hfail] at hpc5
        have hlov_ok : DELTA_NUM * (st4.d m) ^ 2 ≤ DELTA_DEN * (st4.d (m - 1) * st4.d (m + 1) + (st4.lam m1 m0) ^ 2) := by omega
        obtain ⟨st6, s6, rsr2, hpc6, hc6, hx20_6, hmem6, hmat6, hpot6, hinv6⟩ :=
          sr_loop_spec hv hk12 gs4 m hm1 hmk hred4_lt hlov4_lt hnorm4_ne hrem4' hlov_ok
            (fun r hr => by have h := hmu4 r hr; rwa [show 505 + (k - 1 - m) + 1 = 506 + (k - 1 - m) by omega] at h)
            hpc5 hc5 hx20_5 hmat5
        have hpot_next : 1000 ^ swaps * pot st6 ≤ 999 ^ swaps * 2 ^ 2772 := by
          rw [hpot6, hpot4]; exact hpot_inv
        have hfuel' : 13 * (MAX_SWAPS - swaps) + (k - (m + 1)) < fuel := by omega
        obtain ⟨stF, sF, rrest, hpcF, hcF, hmemF, hmatF, hinvF⟩ :=
          ih _ hfuel' swaps (m + 1) le_rfl hinv6 hpot_next hpc6 hc6 hx20_6 hmat6
        have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo rsr |>.thenDo rlov |>.thenDo rsr2
        exact ⟨stF, sF, (rstep.thenDo rrest).mono
            (by unfold lllBudget; omega) (by unfold lllBudget; omega),
          hpcF, hcF, (hmem_s_s5.trans hmem6).trans hmemF, hmatF, hinvF⟩

-- ============================================================================
-- 3. Output Copy & Halt (`417..431`)
-- ============================================================================

theorem readS20_low_limb_toInt (mem : Word → Word) (addr : Nat) (v : Int)
    (hread : readS20 mem addr = v) (hlo : -(2 : Int) ^ 63 ≤ v) (hhi : v < (2 : Int) ^ 63) :
    (mem (word addr)).toInt = v := by
  have hdec : readS20 mem addr =
      ((mem (word addr)).toNat : Int) + (2 : Int) ^ 64 * decodeSigned 19 (fun i => mem (word (addr + 8 * (i + 1)))) := by
    unfold readS20 LIMBS
    change ((mem (word (addr + 8 * 0))).toNat : Int) + _ = _
    simp only [Nat.mul_zero, Nat.add_zero]
  rw [hread] at hdec
  set w : Word := mem (word addr)
  set Q : Int := decodeSigned 19 (fun i => mem (word (addr + 8 * (i + 1))))
  have hw_lt : w.toNat < 2 ^ 64 := w.isLt
  have htoInt : w.toInt = if (w.toNat : Int) < 2 ^ 63 then (w.toNat : Int) else (w.toNat : Int) - 2 ^ 64 := by
    rw [BitVec.toInt_eq_toNat_cond]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · simp
  rw [htoInt]
  split_ifs with hlt <;> omega

theorem out_loop_spec {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {st : LLLState k} (hv : ScratchValid s0 regions) (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hOutValid : ∀ t : Fin k,
      let addr := outBase + 8 * t.val
      addr + 8 ≤ MEMORY_BYTES ∧ addr % 8 = 0 ∧
      regions.permits RiscvArtifact.image addr 8 true = true ∧
      (∀ t' : Fin k, word addr ≠ word (slotAddr s0 t'.val)))
    (hB0_fit : ∀ t : Fin k, -(2 : Int) ^ 63 ≤ st.B ⟨0, hk1⟩ t ∧ st.B ⟨0, hk1⟩ t < (2 : Int) ^ 63)
    {s : State} (hpc : s.pc = pcAt 417) (hc : CoreRegs s0 k outBase inBase s)
    (hmat : StateMatchesLLL s0 k s st) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin 500 500 ∧
      fin.pc = pcAt 431 ∧
      fin.getReg .x5 = 1 ∧ fin.getReg .x10 = 0 ∧
      ∀ t : Fin k, (fin.getMem (word (outBase + 8 * t.val))).toInt = st.B ⟨0, hk1⟩ t := by
  have hloop : ∀ (rem t : Nat) {sC : State}, t + rem = k →
      sC.pc = pcAt 418 → CoreRegs s0 k outBase inBase sC → sC.getReg .x21 = word t →
      (∀ t' : Fin k, (sC.getMem (word (slotAddr s0 t'.val))).toInt = st.B ⟨0, hk1⟩ t') →
      (∀ t' : Fin k, t'.val < t → (sC.getMem (word (outBase + 8 * t'.val))).toInt = st.B ⟨0, hk1⟩ t') →
      ∃ s', BoundedRuns regions RiscvArtifact.image sC s' (13 * rem + 1) (15 * rem + 1) ∧
        s'.pc = pcAt 429 ∧
        ∀ t' : Fin k, (s'.getMem (word (outBase + 8 * t'.val))).toInt = st.B ⟨0, hk1⟩ t' := by
    intro rem
    induction rem with
    | zero =>
      intro t sC htr hpcC hcC hx21C _ hprev
      obtain ⟨s1, r1, hpc1, _, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 429) hpcC (by decide) dec_418 (by decide)
      have hge : BitVec.slt (sC.getReg .x21) (sC.getReg .x9) = false := by
        rw [hx21C, hcC.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
      rw [if_pos hge] at hpc1
      exact ⟨s1, r1.mono (by omega) (by omega), hpc1, fun t' => by rw [hme1]; exact hprev t' (by have := t'.isLt; omega)⟩
    | succ rem ih =>
      intro t sC htr hpcC hcC hx21C hB0 hprev
      have htk : t < k := by omega
      let tf : Fin k := ⟨t, htk⟩
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 429) hpcC (by decide) dec_418 (by decide)
      have hlt : BitVec.slt (sC.getReg .x21) (sC.getReg .x9) = true := by
        rw [hx21C, hcC.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [htk]
      rw [if_neg (by rw [hlt]; decide)] at hpc1
      -- 419..422: x5 = s0 + 160 * t = slotAddr s0 t
      obtain ⟨s2, r2, hpc2, hu2⟩ := exec_mul (regions := regions) hpc1 (by decide) dec_419
      obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by decide) dec_420
      obtain ⟨s4, r4, hpc4, hu4⟩ := exec_mul (regions := regions) hpc3 (by decide) dec_421
      obtain ⟨s5, r5, hpc5, hu5⟩ := exec_add (regions := regions) hpc4 (by decide) dec_422
      have hx5_5 : s5.getReg .x5 = word (slotAddr s0 t) := by
        rw [hu5.get_eq (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide),
            hrg1 .x8, hcC.2.2.1, hu4.get_eq (by decide), hu3.get_eq (by decide), hu3.get_ne (by decide),
            hu2.get_eq (by decide), hu2.get_ne (by decide), hu2.get_ne (by decide),
            show s1.getReg .x0 = 0#64 from rfl, hrg1 .x21, hx21C, hrg1 .x3, hcC.1]
        rw [BitVec.zero_mul, BitVec.zero_add, word_mul_nat, word_add_nat]
        unfold slotAddr; ring_nf
      -- 423: ld x7, 0(x5)
      have ht_N : t < NUM_SLOTS := by unfold NUM_SLOTS; omega
      obtain ⟨s6, r6, hpc6, hu6⟩ := exec_ld (regions := regions) (addr := slotAddr s0 t) hpc5 (by decide) dec_423
        (by rw [hx5_5, show signExtend12 (0#12) = 0#64 from rfl, BitVec.add_zero])
        (by have := hv.limb_inMem ht_N (j := 0) (by decide); simpa using this)
        (by have := hv.limb_aligned t 0; simpa using this)
        (by have := (hv.perm t ht_N 0 (by decide)).1; simpa using this)
      -- 424..425: x6 = outBase + 8 * t
      obtain ⟨s7, r7, hpc7, hu7⟩ := exec_slli (regions := regions) hpc6 (by decide) dec_424
      obtain ⟨s8, r8, hpc8, hu8⟩ := exec_add (regions := regions) hpc7 (by decide) dec_425
      have hx6_8 : s8.getReg .x6 = word (outBase + 8 * t) := by
        rw [hu8.get_eq (by decide), hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
            hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x18, hcC.2.2.2.2.1,
            hu7.get_eq (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
            hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x21, hx21C]
        have hshl : (word t <<< (3#6).toNat) = word (8 * t) := by
          unfold word; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
          rw [show 3 % 2 ^ 6 = 3 from rfl, Nat.mod_eq_of_lt (by omega : t < 2 ^ 64), Nat.shiftLeft_eq,
              Nat.mod_eq_of_lt (by omega : t * 2 ^ 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * t < 2 ^ 64)]
          omega
        rw [hshl, word_add_nat]
      -- 426: sd x7, 0(x6)
      have hOV := hOutValid tf
      obtain ⟨s9, r9, hpc9, hrg9, hms9⟩ := exec_sd (regions := regions) (addr := outBase + 8 * t) hpc8 (by decide) dec_426
        (by rw [hx6_8, show signExtend12 (0#12) = 0#64 from rfl, BitVec.add_zero])
        hOV.1 hOV.2.1 hOV.2.2.1
      -- 427..428: addi x21, x21, 1; jal x0, 418
      obtain ⟨s10, r10, hpc10, hu10⟩ := exec_addi (regions := regions) hpc9 (by decide) dec_427
      obtain ⟨s11, r11, hpc11, hu11⟩ := exec_jal (regions := regions) (tgtIdx := 418) hpc10 (by decide) dec_428 (by decide)
      have hc11 : CoreRegs s0 k outBase inBase s11 :=
        ((((((((((hcC.of_regEq hrg1).of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regEq hrg9)
          |>.of_regUpdate hu10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx21_11 : s11.getReg .x21 = word (t + 1) := by
        rw [hu11.get_ne (by decide), hu10.get_eq (by decide), hrg9 .x21, hu8.get_ne (by decide), hu7.get_ne (by decide),
            hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
            hu2.get_ne (by decide), hrg1 .x21, hx21C, word_add_sext_one]
      have hmem8_C : ∀ a, s8.getMem a = sC.getMem a := fun a => by
        rw [hu8.2, hu7.2, hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hme1]
      have hx7_8 : s8.getReg .x7 = sC.getMem (word (slotAddr s0 t)) := by
        rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hu6.get_eq (by decide),
            hu5.2, hu4.2, hu3.2, hu2.2, hme1]
      have hB0_11 : ∀ t' : Fin k, (s11.getMem (word (slotAddr s0 t'.val))).toInt = st.B ⟨0, hk1⟩ t' := by
        intro t'
        rw [hu11.2, hu10.2, hms9, if_neg (hOV.2.2.2 t').symm, hmem8_C]
        exact hB0 t'
      have hprev_11 : ∀ t' : Fin k, t'.val < t + 1 → (s11.getMem (word (outBase + 8 * t'.val))).toInt = st.B ⟨0, hk1⟩ t' := by
        intro t' ht'
        rw [hu11.2, hu10.2, hms9]
        by_cases heq : t'.val = t
        · have hf : t' = tf := Fin.ext heq
          rw [hf, if_pos rfl, hx7_8]
          exact hB0 tf
        · have hne : word (outBase + 8 * t'.val) ≠ word (outBase + 8 * t) := by
            intro heqW
            have h1 := congrArg BitVec.toNat heqW
            have hlt1 : outBase + 8 * t'.val < 2 ^ 64 := by
              have := (hOutValid t').1; unfold MEMORY_BYTES at this; omega
            have hlt2 : outBase + 8 * t < 2 ^ 64 := by
              have := hOV.1; dsimp only [tf] at this; unfold MEMORY_BYTES at this; omega
            simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
            omega
          rw [if_neg hne, hmem8_C]
          exact hprev t' (by omega)
      obtain ⟨s', rrest, hpc', hout'⟩ := ih (t + 1) (by omega) hpc11 hc11 hx21_11 hB0_11 hprev_11
      have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
        |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11
      exact ⟨s', (rstep.thenDo rrest).mono (by omega) (by omega), hpc', hout'⟩
  -- 417: addi x21, x0, 0
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc (by decide) dec_417
  have hc1 := hc.of_regUpdate hu1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx21_1 : s1.getReg .x21 = word 0 := by rw [hu1.get_eq (by decide), show s.getReg .x0 = 0#64 from rfl]; decide
  have hB0_1 : ∀ t' : Fin k, (s1.getMem (word (slotAddr s0 t'.val))).toInt = st.B ⟨0, hk1⟩ t' := by
    intro t'
    apply readS20_low_limb_toInt _ _ _ _ (hB0_fit t').1 (hB0_fit t').2
    rw [readS20_congr (fun _ _ => hu1.2 _)]
    simpa using hmat.match_B ⟨0, hk1⟩ t'
  obtain ⟨s2, rlp, hpc2, hout2⟩ := hloop k 0 (by omega) hpc1 hc1 hx21_1 hB0_1 (fun _ h => by omega)
  -- 429..430: addi x5, x0, 1; addi x10, x0, 0
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_429
  obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_430
  have rfull := r1.thenDo rlp |>.thenDo r3 |>.thenDo r4
  exact ⟨s4, rfull.mono (by omega) (by omega), hpc4,
    by rw [hu4.get_ne (by decide), hu3.get_eq (by decide), show s2.getReg .x0 = 0#64 from rfl]; decide,
    by rw [hu4.get_eq (by decide), show s3.getReg .x0 = 0#64 from rfl]; decide,
    fun t' => by rw [hu4.2, hu3.2]; exact hout2 t'⟩

-- ============================================================================
-- 4. Full End-to-End Program Certificate for `dim-12`
-- ============================================================================

def CYCLE_BOUND : Nat := 75892000000000
def SPACE_BOUND : Nat := 439200
def GAMMA_NUM : Nat := 2213987
def GAMMA_DEN : Nat := 1000000

theorem layout_valid {p k : Nat} (hk1 : 0 < k) (hkp : k ≤ p) (hp12 : p ≤ 12) :
    DimensionLayoutValid p k RiscvArtifact.image SPACE_BOUND GAMMA_NUM GAMMA_DEN := by
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp12
  have ow : outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := outputLimbs_eq_one hp12 (by decide)
  have hbyte : RiscvArtifact.image.byteSize = 3300 := by
    unfold Riscv.Image.byteSize
    rw [artifact_code_len, artifact_data_len]
  have hdata : Riscv.dataBase RiscvArtifact.image = 2 ^ 64 := by
    unfold Riscv.dataBase Riscv.MEMORY_BYTES
    rw [artifact_data_len]; decide
  have hk12 : k ≤ 12 := by omega
  have hkk : k * k ≤ 144 := Nat.mul_le_mul hk12 hk12
  unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
    inputBytes outputBytes Riscv.MAX_PROGRAM_BYTES DIMENSION_INPUT_BASE WORD_BITS SPACE_BOUND
  rw [iw, ow, hbyte, hdata]
  dsimp only
  omega

theorem lll_program_solves {p k : Nat} (hk1 : 0 < k) (hkp : k ≤ p) (hp12 : p ≤ 12) :
    RiscvDimensionSolvesWithin p k RiscvArtifact.image CYCLE_BOUND SPACE_BOUND GAMMA_NUM GAMMA_DEN := by
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis hinput
  have hk12 : k ≤ 12 := by omega
  have hkk : k * k ≤ 144 := Nat.mul_le_mul hk12 hk12
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp12
  have ow : outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := outputLimbs_eq_one hp12 (by decide)
  have hbits : riscvDimensionEntryBits p ≤ 19 := entryBits_le_19 hp12
  have hfit19 : EntriesFit 19 basis := fun i j =>
    lt_of_lt_of_le (hinput.2 i j) (Nat.pow_le_pow_right (by decide) hbits)
  let regions := dimensionRegions p k RiscvArtifact.image SPACE_BOUND GAMMA_NUM GAMMA_DEN
  let inBase := DIMENSION_INPUT_BASE
  let outBase := riscvDimensionOutputBase p k
  let s0 := regions.scratch.1
  have hbyte : RiscvArtifact.image.byteSize = 3300 := by
    unfold Riscv.Image.byteSize; rw [artifact_code_len, artifact_data_len]
  have hinBytes : inputBytes p k = 8 * (1 + k * k) := by unfold inputBytes; rw [iw]; ring
  have houtBytes : outputBytes p k GAMMA_NUM GAMMA_DEN = 8 * k := by unfold outputBytes; rw [ow]; ring
  have houtBase_eq : outBase = inBase + 8 * (1 + k * k) := by
    dsimp only [outBase, inBase]; unfold riscvDimensionOutputBase; rw [hinBytes]
  have hs0_eq : s0 = outBase + 8 * k := by
    dsimp only [s0, regions, outBase]; unfold dimensionRegions; rw [houtBytes]
  have hscratch_sz : SLOT_BYTES * NUM_SLOTS ≤ regions.scratch.2 := by
    dsimp only [regions]; unfold dimensionRegions fixedSpaceBits WORD_BITS SPACE_BOUND SLOT_BYTES NUM_SLOTS
    rw [hbyte, hinBytes, houtBytes]; dsimp only; omega
  -- 1. ScratchValid
  have hv : ScratchValid s0 regions :=
    { aligned := by rw [hs0_eq, houtBase_eq]; dsimp only [inBase]; unfold DIMENSION_INPUT_BASE; omega
      inMem := by
        rw [hs0_eq, houtBase_eq]; dsimp only [inBase]
        unfold DIMENSION_INPUT_BASE SLOT_BYTES NUM_SLOTS MEMORY_BYTES; omega
      perm := fun slot hslot j hj => by
        have hcont : regionContains regions.scratch (slotAddr s0 slot + 8 * j) 8 = true := by
          unfold regionContains; simp only [decide_eq_true_eq]
          dsimp only [s0] at *; unfold slotAddr SLOT_BYTES NUM_SLOTS LIMBS at *
          omega
        constructor <;> simp [MemoryRegions.permits, hcont] }
  -- 2. Input & Output validity
  have hInValid : ∀ t i : Fin k,
      let addr := inBase + 8 * (k * t.val + i.val + 1)
      addr + 8 ≤ MEMORY_BYTES ∧ addr % 8 = 0 ∧
      regions.permits RiscvArtifact.image addr 8 false = true ∧
      (∀ sl < NUM_SLOTS, ∀ j < LIMBS, word addr ≠ word (slotAddr s0 sl + 8 * j)) := by
    intro t i
    have hkt : k * t.val + i.val + 1 ≤ k * k := by
      have ht := t.isLt; have hi := i.isLt
      calc k * t.val + i.val + 1 ≤ k * t.val + k := by omega
        _ = k * (t.val + 1) := by ring
        _ ≤ k * k := Nat.mul_le_mul_left k (by omega)
    have haddr_lt_s0 : inBase + 8 * (k * t.val + i.val + 1) < s0 := by
      rw [hs0_eq, houtBase_eq]; omega
    refine ⟨by dsimp only [inBase]; unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega,
            by dsimp only [inBase]; unfold DIMENSION_INPUT_BASE; omega, ?_, ?_⟩
    · have hcont : regionContains regions.input (inBase + 8 * (k * t.val + i.val + 1)) 8 = true := by
        unfold regionContains; simp only [decide_eq_true_eq]
        dsimp only [regions, inBase]; unfold dimensionRegions; rw [hinBytes]; dsimp only; omega
      simp [MemoryRegions.permits, hcont]
    · intro sl hsl j hj heq
      have h1 := congrArg BitVec.toNat heq
      have hlt1 : inBase + 8 * (k * t.val + i.val + 1) < 2 ^ 64 := by
        dsimp only [inBase]; unfold DIMENSION_INPUT_BASE; omega
      have hlt2 : slotAddr s0 sl + 8 * j < 2 ^ 64 := by
        have := hv.limb_inMem hsl hj; unfold MEMORY_BYTES at this; omega
      simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
      unfold slotAddr at h1; omega
  have hOutValid : ∀ t : Fin k,
      let addr := outBase + 8 * t.val
      addr + 8 ≤ MEMORY_BYTES ∧ addr % 8 = 0 ∧
      regions.permits RiscvArtifact.image addr 8 true = true ∧
      (∀ t' : Fin k, word addr ≠ word (slotAddr s0 t'.val)) := by
    intro t
    have ht := t.isLt
    refine ⟨by rw [houtBase_eq]; dsimp only [inBase]; unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega,
            by rw [houtBase_eq]; dsimp only [inBase]; unfold DIMENSION_INPUT_BASE; omega, ?_, ?_⟩
    · have hcont : regionContains regions.output (outBase + 8 * t.val) 8 = true := by
        unfold regionContains; simp only [decide_eq_true_eq]
        dsimp only [regions, outBase]; unfold dimensionRegions; rw [houtBytes]; dsimp only; omega
      simp [MemoryRegions.permits, hcont]
    · intro t' heq
      have h1 := congrArg BitVec.toNat heq
      have hlt1 : outBase + 8 * t.val < 2 ^ 64 := by
        rw [houtBase_eq]; dsimp only [inBase]; unfold DIMENSION_INPUT_BASE; omega
      have hlt2 : slotAddr s0 t'.val < 2 ^ 64 := by
        have := hv.limb_inMem (slot := t'.val) (by have := t'.isLt; unfold NUM_SLOTS; omega) (j := 0) (by decide)
        unfold MEMORY_BYTES at this; omega
      simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
      rw [hs0_eq] at h1; unfold slotAddr at h1; omega
  -- 3. Initial state properties
  let sInit := riscvDimensionInitial p RiscvArtifact.image basis SPACE_BOUND GAMMA_NUM GAMMA_DEN
  have hpc0 : sInit.pc = pcAt 0 := by
    dsimp only [sInit]; unfold riscvDimensionInitial initialMachine pcAt word; rfl
  have ha0 : sInit.getReg .x10 = word inBase := by
    dsimp only [sInit, inBase]; unfold riscvDimensionInitial; simp [MachineState.getReg, MachineState.setReg]
  have ha1 : sInit.getReg .x11 = word outBase := by
    dsimp only [sInit, outBase]; unfold riscvDimensionInitial dimensionRegions; simp [MachineState.getReg, MachineState.setReg]
  have ha2 : sInit.getReg .x12 = word k := by
    dsimp only [sInit]; unfold riscvDimensionInitial; simp [MachineState.getReg, MachineState.setReg]
  have ha5 : sInit.getReg .x15 = word s0 := by
    dsimp only [sInit, s0, regions]; unfold riscvDimensionInitial; simp [MachineState.getReg, MachineState.setReg]
  have hInM0 : ∀ t i : Fin k, sInit.getMem (word (inBase + 8 * (k * t.val + i.val + 1))) = BitVec.ofInt 64 (basis t i) := by
    intro t i
    have h := initial_entry RiscvArtifact.image basis hkp hp12 SPACE_BOUND (a := GAMMA_NUM) (b := GAMMA_DEN) t i
    simpa [sInit, inBase, Nat.add_comm 1, Nat.add_assoc] using h
  -- 4. Compose all stages: prologue -> load -> init -> lll_loop -> out_loop -> ecall
  obtain ⟨s1, rpro, hpc1, hc1, hx21_1, hmem1⟩ := prologue_spec regions hpc0 ha0 ha1 ha2 ha5
  obtain ⟨s2, rld, hpc2, hc2, _, hB2⟩ :=
    load_spec hv hk12 hfit19 hInValid hpc1 hc1 hx21_1 (fun t i => (hmem1 _).trans (hInM0 t i))
  obtain ⟨st0, s3, rinit, hpc3, hc3, hx20_3, _, hmat3, hinv0⟩ :=
    init_spec hv hk1 hk12 hinput.1 hfit19 hpc2 hc2 hB2
  have hpot0 : 1000 ^ 0 * pot st0 ≤ 999 ^ 0 * 2 ^ 2772 := by
    obtain ⟨_, _, gs0, _, _, _, _⟩ := hinv0.exists_gs
    simpa using (pot_pos_and_bound hk12 gs0).2
  obtain ⟨stF, s4, rlll, hpc4, hc4, _, hmat4, hinvF⟩ :=
    lll_loop_spec hv hk1 hk12 (13 * MAX_SWAPS + (k - 1)) 0 1 (by omega) hinv0 hpot0 hpc3 hc3 hx20_3 hmat3
  obtain ⟨hshort, hB0_fit⟩ := lll_final_quality hk1 hk12 hinput.1 hinvF
  obtain ⟨sFin, rout, hpcF, hx5F, hx10F, houtF⟩ :=
    out_loop_spec hv hk1 hk12 hOutValid hB0_fit hpc4 hc4 hmat4
  have rAll := rpro.thenDo rld |>.thenDo rinit |>.thenDo rlll |>.thenDo rout
  have hbudget_le : 7 + 16000 + 2100000000 + lllBudget k 0 1 + 500 + 1 ≤ CYCLE_BOUND := by
    unfold lllBudget MAX_SWAPS CYCLE_BOUND; omega
  have hfetch_ecall : fetch RiscvArtifact.image sFin = some (.base .ECALL) :=
    fetch_of_code RiscvArtifact.image sFin 431 (.base .ECALL) (by decide) hpcF dec_431
  obtain ⟨hexit, hstate, hcyc⟩ :=
    rAll.halt_success (fuel := CYCLE_BOUND) hbudget_le hfetch_ecall hx5F hx10F
  refine ⟨hexit, ?_, hcyc.trans hbudget_le⟩
  have hout_eq : riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN
      (execute RiscvArtifact.image CYCLE_BOUND sInit (some regions)).state = stF.B ⟨0, hk1⟩ := by
    funext t
    rw [hstate]
    unfold riscvDimensionOutput
    rw [ow]
    simpa [decodeSigned, outBase] using houtF t
  rw [hout_eq]
  exact hshort

end HermiteSVP.LLL12
