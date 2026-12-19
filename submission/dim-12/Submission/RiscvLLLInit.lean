import Submission.RiscvLLLCore

namespace HermiteSVP.LLL12

open Riscv RiscvZkvm.Rv64

-- ============================================================================
-- 1. Prologue (`0..6` -> `7`)
-- ============================================================================

theorem prologue_spec (regions : MemoryRegions) {s0 k outBase inBase : Nat} {s : State}
    (hpc : s.pc = pcAt 0)
    (ha0 : s.getReg .x10 = word inBase)
    (ha1 : s.getReg .x11 = word outBase)
    (ha2 : s.getReg .x12 = word k)
    (ha5 : s.getReg .x15 = word s0) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 7 7 ∧
      s'.pc = pcAt 7 ∧
      CoreRegs s0 k outBase inBase s' ∧
      s'.getReg .x21 = word 0 ∧
      ∀ a, s'.getMem a = s.getMem a := by
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc (by decide) dec_0
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_1
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_2
  obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_3
  obtain ⟨s5, r5, hpc5, hu5⟩ := exec_addi (regions := regions) hpc4 (by decide) dec_4
  obtain ⟨s6, r6, hpc6, hu6⟩ := exec_addi (regions := regions) hpc5 (by decide) dec_5
  obtain ⟨s7, r7, hpc7, hu7⟩ := exec_addi (regions := regions) hpc6 (by decide) dec_6
  have h160 : (0#64 : Word) + signExtend12 (160#12) = word SLOT_BYTES := by decide
  have h12 : (0#64 : Word) + signExtend12 (12#12) = word 12 := by decide
  have h0 : (0#64 : Word) + signExtend12 (0#12) = word 0 := by decide
  have hc : CoreRegs s0 k outBase inBase s7 :=
    ⟨by rw [hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
            hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide),
            hu1.get_eq (by decide), show s.getReg .x0 = 0#64 from rfl, h160],
     by rw [hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
            hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide),
            show s1.getReg .x0 = 0#64 from rfl, h12],
     by rw [hu7.get_ne (by decide), hu6.get_eq (by decide), hu5.get_ne (by decide),
            hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide),
            hu1.get_ne (by decide), ha5, add_sext_zero],
     by rw [hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_eq (by decide),
            hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide),
            hu1.get_ne (by decide), ha2, add_sext_zero],
     by rw [hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
            hu4.get_eq (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide),
            hu1.get_ne (by decide), ha1, add_sext_zero],
     by rw [hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide),
            hu4.get_ne (by decide), hu3.get_eq (by decide), hu2.get_ne (by decide),
            hu1.get_ne (by decide), ha0, add_sext_zero]⟩
  have hx21 : s7.getReg .x21 = word 0 := by
    rw [hu7.get_eq (by decide), show s6.getReg .x0 = 0#64 from rfl, h0]
  have hmem : ∀ a, s7.getMem a = s.getMem a := fun a => by
    rw [hu7.2, hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]
  have rfull := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
  exact ⟨s7, rfull.mono (by omega) (by omega), hpc7, hc, hx21, hmem⟩

-- ============================================================================
-- 2. Input Loading Loop (`load_i` @7, `load_t` @9 -> `load_done` @25)
-- ============================================================================

private theorem load_t_loop {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {basis0 : Basis k} (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (hfit : EntriesFit 19 basis0)
    (hInValid : ∀ t i : Fin k,
      let addr := inBase + 8 * (k * t.val + i.val + 1)
      addr + 8 ≤ MEMORY_BYTES ∧ addr % 8 = 0 ∧
      regions.permits RiscvArtifact.image addr 8 false = true ∧
      (∀ sl < NUM_SLOTS, ∀ j < LIMBS, word addr ≠ word (slotAddr s0 sl + 8 * j)))
    (i : Fin k) (rem : Nat) :
    ∀ {t : Nat} {s : State}, t + rem = k →
      s.pc = pcAt 9 →
      CoreRegs s0 k outBase inBase s →
      s.getReg .x21 = word i.val →
      s.getReg .x22 = word t →
      (∀ t' i' : Fin k, s.getMem (word (inBase + 8 * (k * t'.val + i'.val + 1))) = BitVec.ofInt 64 (basis0 t' i')) →
      (∀ t' : Fin k, t'.val < t → readS20 s.getMem (slotAddr s0 (12 * i.val + t'.val)) = basis0 t' i) →
      (∀ i' t' : Fin k, i'.val < i.val → readS20 s.getMem (slotAddr s0 (12 * i'.val + t'.val)) = basis0 t' i') →
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' (100 * rem + 1) (102 * rem + 1) ∧
        s'.pc = pcAt 23 ∧
        CoreRegs s0 k outBase inBase s' ∧
        s'.getReg .x21 = word i.val ∧
        MemOnlyScratch s0 s s' ∧
        (∀ t' : Fin k, readS20 s'.getMem (slotAddr s0 (12 * i.val + t'.val)) = basis0 t' i) ∧
        (∀ i' t' : Fin k, i'.val < i.val → readS20 s'.getMem (slotAddr s0 (12 * i'.val + t'.val)) = basis0 t' i') := by
  induction rem with
  | zero =>
    intro t s htr hpc hc hx21 hx22 _ hprevT hprevI
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 23) hpc (by decide) dec_9 (by decide)
    have hge : BitVec.slt (s.getReg .x22) (s.getReg .x9) = false := by
      rw [hx22, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
    rw [if_pos hge] at hpc1
    exact ⟨s1, r1.mono (by omega) (by omega), hpc1, hc.of_regEq hrg1, (hrg1 .x21).trans hx21,
      MemOnlyScratch.of_memEq hme1,
      fun t' => (readS20_congr (fun _ _ => hme1 _)).trans (hprevT t' (by have := t'.isLt; omega)),
      fun i' t' hi' => (readS20_congr (fun _ _ => hme1 _)).trans (hprevI i' t' hi')⟩
  | succ rem ih =>
    intro t s htr hpc hc hx21 hx22 hInM hprevT hprevI
    have htk : t < k := by omega
    let tf : Fin k := ⟨t, htk⟩
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 23) hpc (by decide) dec_9 (by decide)
    have hlt : BitVec.slt (s.getReg .x22) (s.getReg .x9) = true := by
      rw [hx22, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [htk]
    rw [if_neg (by rw [hlt]; decide)] at hpc1
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_mul (regions := regions) hpc1 (by decide) dec_10
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by decide) dec_11
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_12
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_slli (regions := regions) hpc4 (by decide) dec_13
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_add (regions := regions) hpc5 (by decide) dec_14
    have hx5_6 : s6.getReg .x5 = word (inBase + 8 * (k * t + i.val + 1)) := by
      rw [hu6.get_eq (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
          hu2.get_ne (by decide), hrg1 .x19, hc.2.2.2.2.2,
          hu5.get_eq (by decide), hu4.get_eq (by decide), hu3.get_eq (by decide),
          hu2.get_eq (by decide), hrg1 .x9, hc.2.2.2.1, hrg1 .x22, hx22,
          hu2.get_ne (by decide), hrg1 .x21, hx21]
      rw [word_mul_nat, word_add_nat, word_add_sext_one]
      have hshl : (word (k * t + i.val + 1) <<< (3#6).toNat) = word (8 * (k * t + i.val + 1)) := by
        unfold word; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
        have hkt : k * t ≤ 12 * 12 := Nat.mul_le_mul hk12 (by omega)
        have hlt1 : k * t + i.val + 1 < 2 ^ 60 := by have := i.isLt; omega
        rw [show 3 % 2 ^ 6 = 3 from rfl, Nat.mod_eq_of_lt (by omega : k * t + i.val + 1 < 2 ^ 64), Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : (k * t + i.val + 1) * 2 ^ 3 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * (k * t + i.val + 1) < 2 ^ 64)]
        omega
      rw [hshl, word_add_nat]
    have hmem6 : ∀ a, s6.getMem a = s.getMem a := fun a => by
      rw [hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hme1]
    have haddr6 : s6.getReg .x5 + signExtend12 (0#12) = word (inBase + 8 * (k * t + i.val + 1)) := by
      rw [hx5_6, add_sext_zero]
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_ld (regions := regions) hpc6 (by decide) dec_15 haddr6
      (hInValid tf i).1 (hInValid tf i).2.1 (hInValid tf i).2.2.1
    have hx11_7 : s7.getReg .x11 = BitVec.ofInt 64 (basis0 tf i) := by
      rw [hu7.get_eq (by decide), hmem6]; exact hInM tf i
    have hc7 : CoreRegs s0 k outBase inBase s7 :=
      ((((((hc.of_regEq hrg1).of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx21_7 : s7.getReg .x21 = word i.val := by
      rw [hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x21, hx21]
    have hx22_7 : s7.getReg .x22 = word t := by
      rw [hu7.get_ne (by decide), hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x22, hx22]
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_mat0_addr regions hpc7 (by decide) dec_16 dec_17 dec_18 dec_19
      (by decide) (by decide) (by decide) (by decide) hc7.1 hc7.2.1 hc7.2.2.1 hx21_7 hx22_7
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_jal (regions := regions) (tgtIdx := 534) hpc8 (by decide) dec_20 (by decide)
    have hsl : 12 * i.val + t < NUM_SLOTS := by have := i.isLt; unfold NUM_SLOTS; omega
    obtain ⟨s10, rset, hpc10, hregs10, hmem10, hval10⟩ :=
      set_i64_spec hv hsl (by decide) hpc9 (hu9.get_eq (by decide))
        (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hc7.1])
        (by rw [hu9.get_ne (by decide), hu8.get_eq (by decide)])
        (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hx11_7])
    have hval_B : readS20 s10.getMem (slotAddr s0 (12 * i.val + t)) = basis0 tf i := by
      rw [hval10]
      have hf : (basis0 tf i).natAbs < 2 ^ 19 := hfit tf i
      exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    have hmem_s_s10 : MemOnlySlot s0 (12 * i.val + t) s s10 :=
      (MemOnlySlot.of_eq (fun a => by rw [hu9.2, hu8.2, hu7.2, hmem6])).trans hmem10
    obtain ⟨s11, r11, hpc11, hu11⟩ := exec_addi (regions := regions) hpc10 (by decide) dec_21
    obtain ⟨s12, r12, hpc12, hu12⟩ := exec_jal (regions := regions) (tgtIdx := 9) hpc11 (by decide) dec_22 (by decide)
    have hmem_s_s12 : MemOnlySlot s0 (12 * i.val + t) s s12 :=
      hmem_s_s10.of_memEq (fun a => by rw [hu12.2, hu11.2])
    have hc12 : CoreRegs s0 k outBase inBase s12 :=
      ((((hc7.of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs10)
        |>.of_regUpdate hu11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx21_12 : s12.getReg .x21 = word i.val := by
      rw [hu12.get_ne (by decide), hu11.get_ne (by decide), hregs10.2.2.2.2.2.2.2.1,
          hu9.get_ne (by decide), hu8.get_ne (by decide), hx21_7]
    have hx22_12 : s12.getReg .x22 = word (t + 1) := by
      rw [hu12.get_ne (by decide), hu11.get_eq (by decide), hregs10.2.2.2.2.2.2.2.2.1,
          hu9.get_ne (by decide), hu8.get_ne (by decide), hx22_7, word_add_sext_one]
    have hInM12 : ∀ t' i' : Fin k, s12.getMem (word (inBase + 8 * (k * t'.val + i'.val + 1))) = BitVec.ofInt 64 (basis0 t' i') := by
      intro t' i'
      rw [hmem_s_s12 _ (fun j hj => (hInValid t' i').2.2.2 _ hsl j hj)]
      exact hInM t' i'
    have hprevT12 : ∀ t' : Fin k, t'.val < t + 1 → readS20 s12.getMem (slotAddr s0 (12 * i.val + t'.val)) = basis0 t' i := by
      intro t' ht'
      by_cases heq : t'.val = t
      · have : t' = tf := Fin.ext heq
        rw [this, readS20_congr (fun _ _ => by rw [hu12.2, hu11.2])]; exact hval_B
      · rw [hmem_s_s12.readS20_other hv.inMem hsl (by have := i.isLt; have := t'.isLt; unfold NUM_SLOTS; omega) (by omega)]
        exact hprevT t' (by omega)
    have hprevI12 : ∀ i' t' : Fin k, i'.val < i.val → readS20 s12.getMem (slotAddr s0 (12 * i'.val + t'.val)) = basis0 t' i' := by
      intro i' t' hi'
      rw [hmem_s_s12.readS20_other hv.inMem hsl (by have := i'.isLt; have := t'.isLt; unfold NUM_SLOTS; omega)
          (by have := t'.isLt; omega)]
      exact hprevI i' t' hi'
    obtain ⟨fin, rrest, hpcF, hcF, hx21F, hmemF, hTF, hIF⟩ :=
      ih (t := t + 1) (by omega) hpc12 hc12 hx21_12 hx22_12 hInM12 hprevT12 hprevI12
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
      |>.thenDo r8 |>.thenDo r9 |>.thenDo rset |>.thenDo r11 |>.thenDo r12
    have rfull := rstep.thenDo rrest
    exact ⟨fin, rfull.mono (by omega) (by omega), hpcF, hcF, hx21F,
      (MemOnlyScratch.of_slot hsl hmem_s_s12).trans hmemF, hTF, hIF⟩

theorem load_spec {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {basis0 : Basis k} (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (hfit : EntriesFit 19 basis0)
    (hInValid : ∀ t i : Fin k,
      let addr := inBase + 8 * (k * t.val + i.val + 1)
      addr + 8 ≤ MEMORY_BYTES ∧ addr % 8 = 0 ∧
      regions.permits RiscvArtifact.image addr 8 false = true ∧
      (∀ sl < NUM_SLOTS, ∀ j < LIMBS, word addr ≠ word (slotAddr s0 sl + 8 * j)))
    {s : State} (hpc : s.pc = pcAt 7)
    (hc : CoreRegs s0 k outBase inBase s)
    (hx21 : s.getReg .x21 = word 0)
    (hInM : ∀ t i : Fin k, s.getMem (word (inBase + 8 * (k * t.val + i.val + 1))) = BitVec.ofInt 64 (basis0 t i)) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 16000 16000 ∧
      s'.pc = pcAt 25 ∧
      CoreRegs s0 k outBase inBase s' ∧
      MemOnlyScratch s0 s s' ∧
      ∀ i t : Fin k, readS20 s'.getMem (slotAddr s0 (12 * i.val + t.val)) = basis0 t i := by
  have hloop : ∀ (rem i : Nat) {s : State}, i + rem = k →
      s.pc = pcAt 7 → CoreRegs s0 k outBase inBase s → s.getReg .x21 = word i →
      (∀ t' i' : Fin k, s.getMem (word (inBase + 8 * (k * t'.val + i'.val + 1))) = BitVec.ofInt 64 (basis0 t' i')) →
      (∀ i' t' : Fin k, i'.val < i → readS20 s.getMem (slotAddr s0 (12 * i'.val + t'.val)) = basis0 t' i') →
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' (1250 * rem + 1) (1250 * rem + 1) ∧
        s'.pc = pcAt 25 ∧ CoreRegs s0 k outBase inBase s' ∧ MemOnlyScratch s0 s s' ∧
        ∀ i' t' : Fin k, readS20 s'.getMem (slotAddr s0 (12 * i'.val + t'.val)) = basis0 t' i' := by
    intro rem
    induction rem with
    | zero =>
      intro i s hir hpc hc hx21 _ hprev
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 25) hpc (by decide) dec_7 (by decide)
      have hge : BitVec.slt (s.getReg .x21) (s.getReg .x9) = false := by
        rw [hx21, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
      rw [if_pos hge] at hpc1
      exact ⟨s1, r1.mono (by omega) (by omega), hpc1, hc.of_regEq hrg1, MemOnlyScratch.of_memEq hme1,
        fun i' t' => (readS20_congr (fun _ _ => hme1 _)).trans (hprev i' t' (by have := i'.isLt; omega))⟩
    | succ rem ih =>
      intro i s hir hpc hc hx21 hInM hprev
      have hik : i < k := by omega
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 25) hpc (by decide) dec_7 (by decide)
      have hlt : BitVec.slt (s.getReg .x21) (s.getReg .x9) = true := by
        rw [hx21, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [hik]
      rw [if_neg (by rw [hlt]; decide)] at hpc1
      obtain ⟨s2, r2, hpc2, hu2⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_8
      have hc2 : CoreRegs s0 k outBase inBase s2 :=
        (hc.of_regEq hrg1).of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx21_2 : s2.getReg .x21 = word i := by rw [hu2.get_ne (by decide), hrg1 .x21, hx21]
      have hx22_2 : s2.getReg .x22 = word 0 := by rw [hu2.get_eq (by decide), show s1.getReg .x0 = 0#64 from rfl]; decide
      have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [hu2.2, hme1]
      obtain ⟨s3, r3, hpc3, hc3, hx21_3, hmem3, hT3, hI3⟩ :=
        load_t_loop hv hk12 hfit hInValid ⟨i, hik⟩ k (t := 0) (by omega) hpc2 hc2 hx21_2 hx22_2
          (fun t' i' => (hmem2 _).trans (hInM t' i'))
          (fun t' ht' => by omega)
          (fun i' t' hi' => (readS20_congr (fun _ _ => hmem2 _)).trans (hprev i' t' hi'))
      obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_23
      obtain ⟨s5, r5, hpc5, hu5⟩ := exec_jal (regions := regions) (tgtIdx := 7) hpc4 (by decide) dec_24 (by decide)
      have hc5 : CoreRegs s0 k outBase inBase s5 :=
        (hc3.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx21_5 : s5.getReg .x21 = word (i + 1) := by
        rw [hu5.get_ne (by decide), hu4.get_eq (by decide), hx21_3, word_add_sext_one]
      have hmem_s_s5 : MemOnlyScratch s0 s s5 :=
        ((MemOnlyScratch.of_memEq hmem2).trans hmem3).trans (MemOnlyScratch.of_memEq (fun a => by rw [hu5.2, hu4.2]))
      have hprev5 : ∀ i' t' : Fin k, i'.val < i + 1 → readS20 s5.getMem (slotAddr s0 (12 * i'.val + t'.val)) = basis0 t' i' := by
        intro i' t' hi'
        rw [readS20_congr (fun _ _ => by rw [hu5.2, hu4.2])]
        by_cases heq : i'.val = i
        · have : i' = ⟨i, hik⟩ := Fin.ext heq; rw [this]; exact hT3 t'
        · exact hI3 i' t' (by dsimp; omega)
      have hInM5 : ∀ t' i' : Fin k, s5.getMem (word (inBase + 8 * (k * t'.val + i'.val + 1))) = BitVec.ofInt 64 (basis0 t' i') :=
        fun t' i' => (hmem_s_s5 _ (hInValid t' i').2.2.2).trans (hInM t' i')
      obtain ⟨fin, rrest, hpcF, hcF, hmemF, hBF⟩ := ih (i + 1) (by omega) hpc5 hc5 hx21_5 hInM5 hprev5
      have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5
      have rfull := rstep.thenDo rrest
      exact ⟨fin, rfull.mono (by omega) (by omega), hpcF, hcF, hmem_s_s5.trans hmemF, hBF⟩
  obtain ⟨fin, r, hpcF, hcF, hmemF, hBF⟩ := hloop k 0 (by omega) hpc hc hx21 hInM (fun _ _ h => by omega)
  exact ⟨fin, r.mono (by omega) (by omega), hpcF, hcF, hmemF, hBF⟩

-- ============================================================================
-- 3. Initial Exact Gram-Schmidt (`init_i` @31, `init_j` @33, `init_dot` @39, `init_l` @65)
-- ============================================================================

private theorem init_dot_loop {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {st0 : LLLState k} (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (hB_fit : ∀ u t : Fin k, |st0.B u t| < (2 : Int) ^ 19)
    (i j : Fin k) (rem : Nat) :
    ∀ {t : Nat} {s : State}, t + rem = k →
      s.pc = pcAt 39 →
      CoreRegs s0 k outBase inBase s →
      s.getReg .x21 = word i.val →
      s.getReg .x22 = word j.val →
      s.getReg .x23 = word t →
      (∀ u v : Fin k, readS20 s.getMem (slotAddr s0 (12 * u.val + v.val)) = st0.B u v) →
      readS20 s.getMem (slotAddr s0 301) = ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < t), st0.B i r * st0.B j r →
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' (8000 * rem + 1) (9000 * rem + 1) ∧
        s'.pc = pcAt 64 ∧
        CoreRegs s0 k outBase inBase s' ∧
        s'.getReg .x21 = word i.val ∧
        s'.getReg .x22 = word j.val ∧
        MemOnlySlots s0 [301, 302] s s' ∧
        readS20 s'.getMem (slotAddr s0 301) = dotZ (st0.B i) (st0.B j) := by
  induction rem with
  | zero =>
    intro t s htr hpc hc hx21 hx22 hx23 _ hT0
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 64) hpc (by decide) dec_39 (by decide)
    have hge : BitVec.slt (s.getReg .x23) (s.getReg .x9) = false := by
      rw [hx23, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
    rw [if_pos hge] at hpc1
    have hfilt : Finset.univ.filter (fun r : Fin k => r.val < t) = Finset.univ := by
      ext r; simp [show r.val < t by have := r.isLt; omega]
    exact ⟨s1, r1.mono (by omega) (by omega), hpc1, hc.of_regEq hrg1,
      (hrg1 .x21).trans hx21, (hrg1 .x22).trans hx22, MemOnlySlots.of_eq hme1,
      by rw [readS20_congr (fun _ _ => hme1 _), hT0, hfilt]; rfl⟩
  | succ rem ih =>
    intro t s htr hpc hc hx21 hx22 hx23 hB hT0
    have htk : t < k := by omega
    let tf : Fin k := ⟨t, htk⟩
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 64) hpc (by decide) dec_39 (by decide)
    have hlt : BitVec.slt (s.getReg .x23) (s.getReg .x9) = true := by
      rw [hx23, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [htk]
    rw [if_neg (by rw [hlt]; decide)] at hpc1
    have hc1 := hc.of_regEq hrg1
    have hx21_1 : s1.getReg .x21 = word i.val := (hrg1 .x21).trans hx21
    have hx22_1 : s1.getReg .x22 = word j.val := (hrg1 .x22).trans hx22
    have hx23_1 : s1.getReg .x23 = word t := (hrg1 .x23).trans hx23
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_slot_addr regions 302 hpc1 (by decide) dec_40 dec_41 dec_42 (by decide)
      hc1.1 hc1.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_mat0_addr regions hpc2 (by decide) dec_43 dec_44 dec_45 dec_46
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu2.get_ne (by decide), hc1.1]) (by rw [hu2.get_ne (by decide), hc1.2.1])
      (by rw [hu2.get_ne (by decide), hc1.2.2.1]) (by rw [hu2.get_ne (by decide), hx21_1])
      (by rw [hu2.get_ne (by decide), hx23_1])
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_mat0_addr regions hpc3 (by decide) dec_47 dec_48 dec_49 dec_50
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.2.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.2.2.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hx22_1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hx23_1])
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc4 (by decide) dec_51 (by decide)
    have hsi : 12 * i.val + t < NUM_SLOTS := by have := i.isLt; unfold NUM_SLOTS; omega
    have hsj : 12 * j.val + t < NUM_SLOTS := by have := j.isLt; unfold NUM_SLOTS; omega
    obtain ⟨s6, rmul, hpc6, hregs6, hmem6, hmul6⟩ :=
      mul20_spec (dstSlot := 302) (aSlot := 12 * i.val + t) (bSlot := 12 * j.val + t)
        hv (by decide) hsi hsj (by have := i.isLt; omega) (by have := j.isLt; omega) (by decide) hpc5 (hu5.get_eq (by decide))
        (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
        (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide)])
        (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_eq (by decide)])
        (by rw [hu5.get_ne (by decide), hu4.get_eq (by decide)])
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hu5.2, hu4.2, hu3.2, hu2.2, hme1]
    have hprod_bound : |st0.B i tf * st0.B j tf| < (2 : Int) ^ 38 := by
      rw [abs_mul]
      have h1 := hB_fit i tf; have h2 := hB_fit j tf
      have h38 : (2 : Int) ^ 19 * (2 : Int) ^ 19 = (2 : Int) ^ 38 := by norm_num
      nlinarith [abs_nonneg (st0.B i tf), abs_nonneg (st0.B j tf)]
    have hT1_val : readS20 s6.getMem (slotAddr s0 302) = st0.B i tf * st0.B j tf := by
      have hBi : readS20 s5.getMem (slotAddr s0 (12 * i.val + t)) = st0.B i tf :=
        (readS20_congr (fun _ _ => hmem5 _)).trans (hB i tf)
      have hBj : readS20 s5.getMem (slotAddr s0 (12 * j.val + t)) = st0.B j tf :=
        (readS20_congr (fun _ _ => hmem5 _)).trans (hB j tf)
      have ⟨hlo, hhi⟩ := abs_lt_pow_imp_half20 (by decide) hprod_bound
      exact (readS20_mul_of_modEq hmul6 (by rw [hBi, hBj]; exact le_of_lt hlo)
        (by rw [hBi, hBj]; exact hhi)).trans (by rw [hBi, hBj])
    have hc6 : CoreRegs s0 k outBase inBase s6 :=
      ((((hc1.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs6
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_slot_addr regions 301 hpc6 (by decide) dec_52 dec_53 dec_54 (by decide)
      hc6.1 hc6.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_slot_addr regions 301 hpc7 (by decide) dec_55 dec_56 dec_57 (by decide)
      (by rw [hu7.get_ne (by decide), hc6.1]) (by rw [hu7.get_ne (by decide), hc6.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_slot_addr regions 302 hpc8 (by decide) dec_58 dec_59 dec_60 (by decide)
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.1])
      (by rw [hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_jal (regions := regions) (tgtIdx := 550) hpc9 (by decide) dec_61 (by decide)
    obtain ⟨s11, c11, _, radd, hpc11, hregs11, hmem11, hadd11⟩ :=
      add20_spec (dstSlot := 301) (aSlot := 301) (bSlot := 302)
        hv (by decide) (by decide) (by decide) (by decide) hpc10 (hu10.get_eq (by decide))
        (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hc6.1])
        (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_eq (by decide)])
        (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_eq (by decide)])
        (by rw [hu10.get_ne (by decide), hu9.get_eq (by decide)])
    have hmem10_6 : ∀ a, s10.getMem a = s6.getMem a := fun a => by rw [hu10.2, hu9.2, hu8.2, hu7.2]
    have hT0_10 : readS20 s10.getMem (slotAddr s0 301) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < t), st0.B i r * st0.B j r := by
      rw [readS20_congr (fun _ _ => hmem10_6 _), hmem6.readS20_other hv.inMem (by decide) (by decide) (by decide),
          readS20_congr (fun _ _ => hmem5 _), hT0]
    have hT1_10 : readS20 s10.getMem (slotAddr s0 302) = st0.B i tf * st0.B j tf :=
      (readS20_congr (fun _ _ => hmem10_6 _)).trans hT1_val
    have hsum_new_eq : (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < t), st0.B i r * st0.B j r) +
        st0.B i tf * st0.B j tf =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < t + 1), st0.B i r * st0.B j r := by
      have hfilt : Finset.univ.filter (fun r : Fin k => r.val < t + 1) =
          insert tf (Finset.univ.filter (fun r : Fin k => r.val < t)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, tf]; omega
      rw [hfilt, Finset.sum_insert (by simp [tf]), add_comm]
    have hsum_bound : |∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < t + 1), st0.B i r * st0.B j r| ≤ (2 : Int) ^ 42 := by
      have h1 : ∀ r ∈ Finset.univ.filter (fun r : Fin k => r.val < t + 1), |st0.B i r * st0.B j r| ≤ (2 : Int) ^ 38 := by
        intro r _; rw [abs_mul]
        have ha := hB_fit i r; have hb := hB_fit j r
        have h38 : (2 : Int) ^ 19 * (2 : Int) ^ 19 = (2 : Int) ^ 38 := by norm_num
        nlinarith [abs_nonneg (st0.B i r), abs_nonneg (st0.B j r)]
      calc |∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < t + 1), st0.B i r * st0.B j r|
          ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < t + 1), |st0.B i r * st0.B j r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin k => r.val < t + 1), (2 : Int) ^ 38 := Finset.sum_le_sum h1
        _ = ((Finset.univ.filter (fun r : Fin k => r.val < t + 1)).card : Int) * (2 : Int) ^ 38 := by simp
        _ ≤ 12 * (2 : Int) ^ 38 := by
            have hcard : (Finset.univ.filter (fun r : Fin k => r.val < t + 1)).card ≤ 12 :=
              (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hk12)
            have hcardI : ((Finset.univ.filter (fun r : Fin k => r.val < t + 1)).card : Int) ≤ 12 := by exact_mod_cast hcard
            nlinarith
        _ ≤ (2 : Int) ^ 42 := by norm_num
    have ⟨h42_lo, h42_hi⟩ := abs_le_pow_imp_half20 (by decide) hsum_bound
    have hT0_11 : readS20 s11.getMem (slotAddr s0 301) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < t + 1), st0.B i r * st0.B j r := by
      rw [readS20_add_of_u hadd11
        (by rw [hT0_10, hT1_10, hsum_new_eq]; exact le_of_lt h42_lo)
        (by rw [hT0_10, hT1_10, hsum_new_eq]; exact h42_hi),
        hT0_10, hT1_10, hsum_new_eq]
    obtain ⟨s12, r12, hpc12, hu12⟩ := exec_addi (regions := regions) hpc11 (by decide) dec_62
    obtain ⟨s13, r13, hpc13, hu13⟩ := exec_jal (regions := regions) (tgtIdx := 39) hpc12 (by decide) dec_63 (by decide)
    have hmem_s_s13 : MemOnlySlots s0 [301, 302] s s13 :=
      (((MemOnlySlots.of_eq hmem5).trans (MemOnlySlots.of_slot (by simp) hmem6))
        |>.of_memEq hmem10_6 |>.trans (MemOnlySlots.of_slot (by simp) hmem11)).of_memEq (fun a => by rw [hu13.2, hu12.2])
    have hc13 : CoreRegs s0 k outBase inBase s13 :=
      ((((((hc6.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs11)
        |>.of_regUpdate hu12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx21_13 : s13.getReg .x21 = word i.val := by
      rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hregs11.2.2.2.2.2.2.2.1,
          hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
          hregs6.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
          hu2.get_ne (by decide), hx21_1]
    have hx22_13 : s13.getReg .x22 = word j.val := by
      rw [hu13.get_ne (by decide), hu12.get_ne (by decide), hregs11.2.2.2.2.2.2.2.2.1,
          hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
          hregs6.2.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
          hu2.get_ne (by decide), hx22_1]
    have hx23_13 : s13.getReg .x23 = word (t + 1) := by
      rw [hu13.get_ne (by decide), hu12.get_eq (by decide), hregs11.2.2.2.2.2.2.2.2.2.1,
          hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
          hregs6.2.2.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
          hu2.get_ne (by decide), hx23_1, word_add_sext_one]
    have hB13 : ∀ u v : Fin k, readS20 s13.getMem (slotAddr s0 (12 * u.val + v.val)) = st0.B u v := fun u v =>
      (hmem_s_s13.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact ⟨by decide, by have := u.isLt; have := v.isLt; omega⟩)).trans (hB u v)
    obtain ⟨fin, rrest, hpcF, hcF, hx21F, hx22F, hmemF, hT0F⟩ :=
      ih (t := t + 1) (by omega) hpc13 hc13 hx21_13 hx22_13 hx23_13 hB13
        ((readS20_congr (fun _ _ => by rw [hu13.2, hu12.2])).trans hT0_11)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo rmul |>.thenDo r7
      |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo radd |>.thenDo r12 |>.thenDo r13
    have rfull := rstep.thenDo rrest
    exact ⟨fin, rfull.mono (by omega) (by omega), hpcF, hcF, hx21F, hx22F, hmem_s_s13.trans hmemF, hT0F⟩

private theorem init_l_loop {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {st0 : LLLState k} {S : Fin k → Fin k → Nat → Int}
    (hv : ScratchValid s0 regions) (hk12 : k ≤ 12)
    (hd_pos : ∀ m ≤ k, 0 < st0.d m)
    (hS_rec : ∀ i j : Fin k, j ≤ i → ∀ l (hl : l < j.val),
      st0.d l ∣ (st0.d (l + 1) * S i j l - st0.lam i ⟨l, Nat.lt_trans hl j.isLt⟩ * st0.lam j ⟨l, Nat.lt_trans hl j.isLt⟩) ∧
      S i j (l + 1) = (st0.d (l + 1) * S i j l - st0.lam i ⟨l, Nat.lt_trans hl j.isLt⟩ * st0.lam j ⟨l, Nat.lt_trans hl j.isLt⟩) / st0.d l ∧
      |st0.d (l + 1) * S i j l| ≤ (2 : Int) ^ 1000 ∧
      |st0.lam i ⟨l, Nat.lt_trans hl j.isLt⟩ * st0.lam j ⟨l, Nat.lt_trans hl j.isLt⟩| ≤ (2 : Int) ^ 1000 ∧
      |st0.d (l + 1) * S i j l - st0.lam i ⟨l, Nat.lt_trans hl j.isLt⟩ * st0.lam j ⟨l, Nat.lt_trans hl j.isLt⟩| ≤ (2 : Int) ^ 1001)
    (i j : Fin k) (hji : j ≤ i) (rem : Nat) :
    ∀ {l : Nat} {s : State}, l + rem = j.val →
      s.pc = pcAt 65 →
      CoreRegs s0 k outBase inBase s →
      s.getReg .x21 = word i.val →
      s.getReg .x22 = word j.val →
      s.getReg .x23 = word l →
      (∀ r ≤ j.val, readS20 s.getMem (slotAddr s0 (288 + r)) = st0.d r) →
      (∀ r : Fin k, r.val < j.val → readS20 s.getMem (slotAddr s0 (144 + 12 * i.val + r.val)) = st0.lam i r) →
      (∀ r : Fin k, r.val < j.val → readS20 s.getMem (slotAddr s0 (144 + 12 * j.val + r.val)) = st0.lam j r) →
      readS20 s.getMem (slotAddr s0 301) = S i j l →
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' (1100000 * rem + 1) (1100000 * rem + 1) ∧
        s'.pc = pcAt 113 ∧
        CoreRegs s0 k outBase inBase s' ∧
        s'.getReg .x21 = word i.val ∧
        s'.getReg .x22 = word j.val ∧
        MemOnlySlots s0 [301, 302, 303, 309, 310, 311] s s' ∧
        readS20 s'.getMem (slotAddr s0 301) = S i j j.val := by
  induction rem with
  | zero =>
    intro l s hlr hpc hc hx21 hx22 hx23 _ _ _ hT0
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 113) hpc (by decide) dec_65 (by decide)
    have hge : BitVec.slt (s.getReg .x23) (s.getReg .x22) = false := by
      rw [hx23, hx22, bv64_slt_word_iff (by have := j.isLt; omega) (by have := j.isLt; omega)]; simp; omega
    rw [if_pos hge] at hpc1
    have hlj : l = j.val := by omega
    exact ⟨s1, r1.mono (by omega) (by omega), hpc1, hc.of_regEq hrg1,
      (hrg1 .x21).trans hx21, (hrg1 .x22).trans hx22, MemOnlySlots.of_eq hme1,
      by rw [readS20_congr (fun _ _ => hme1 _), hT0, hlj]⟩
  | succ rem ih =>
    intro l s hlr hpc hc hx21 hx22 hx23 hD hLi hLj hT0
    have hlj : l < j.val := by omega
    let lf : Fin k := ⟨l, Nat.lt_trans hlj j.isLt⟩
    have ⟨hdvd, hSnext, hp1_b, hp2_b, hdiff_b⟩ := hS_rec i j hji l hlj
    have h1001_lt : (2 : Int) ^ 1001 < (HALF20 : Int) := by unfold HALF20; exact pow_lt_pow_right₀ (by decide) (by decide)
    have h1000_lt : (2 : Int) ^ 1000 < (HALF20 : Int) := by unfold HALF20; exact pow_lt_pow_right₀ (by decide) (by decide)
    obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 113) hpc (by decide) dec_65 (by decide)
    have hlt : BitVec.slt (s.getReg .x23) (s.getReg .x22) = true := by
      rw [hx23, hx22, bv64_slt_word_iff (by have := j.isLt; omega) (by have := j.isLt; omega)]; simp [hlj]
    rw [if_neg (by rw [hlt]; decide)] at hpc1
    have hc1 := hc.of_regEq hrg1
    have hx21_1 : s1.getReg .x21 = word i.val := (hrg1 .x21).trans hx21
    have hx22_1 : s1.getReg .x22 = word j.val := (hrg1 .x22).trans hx22
    have hx23_1 : s1.getReg .x23 = word l := (hrg1 .x23).trans hx23
    -- T1 = d[l+1] * T0
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_slot_addr regions 302 hpc1 (by decide) dec_66 dec_67 dec_68 (by decide)
      hc1.1 hc1.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_addi (regions := regions) hpc2 (by decide) dec_69
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_d_addr regions hpc3 (by decide) dec_70 dec_71 dec_72 (by decide) (by decide) (by decide)
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.2.2.1])
      (by rw [hu3.get_eq (by decide), hu2.get_ne (by decide), hx23_1, word_add_sext_one])
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_slot_addr regions 301 hpc4 (by decide) dec_73 dec_74 dec_75 (by decide)
      (by rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
      (by rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc5 (by decide) dec_76 (by decide)
    have hdl1_N : 288 + (l + 1) < NUM_SLOTS := by have := j.isLt; unfold NUM_SLOTS; omega
    obtain ⟨s7, rmul1, hpc7, hregs7, hmem7, hmul7⟩ :=
      mul20_spec (dstSlot := 302) (aSlot := 288 + (l + 1)) (bSlot := 301)
        hv (by decide) hdl1_N (by decide) (by have := j.isLt; omega) (by decide) (by decide) hpc6 (hu6.get_eq (by decide))
        (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
        (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_eq (by decide)])
        (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_eq (by decide)])
        (by rw [hu6.get_ne (by decide), hu5.get_eq (by decide)])
    have hmem6 : ∀ a, s6.getMem a = s.getMem a := fun a => by rw [hu6.2, hu5.2, hu4.2, hu3.2, hu2.2, hme1]
    have hT1_7 : readS20 s7.getMem (slotAddr s0 302) = st0.d (l + 1) * S i j l := by
      have ha : readS20 s6.getMem (slotAddr s0 (288 + (l + 1))) = st0.d (l + 1) :=
        (readS20_congr (fun _ _ => hmem6 _)).trans (hD (l + 1) (by omega))
      have hb : readS20 s6.getMem (slotAddr s0 301) = S i j l :=
        (readS20_congr (fun _ _ => hmem6 _)).trans hT0
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hp1_b
      exact (readS20_mul_of_modEq hmul7 (by rw [ha, hb]; exact le_of_lt hlo)
        (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    have hc7 : CoreRegs s0 k outBase inBase s7 :=
      (((((hc1.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs7
    have hx21_7 : s7.getReg .x21 = word i.val := by
      rw [hregs7.2.2.2.2.2.2.2.1, hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hx21_1]
    have hx22_7 : s7.getReg .x22 = word j.val := by
      rw [hregs7.2.2.2.2.2.2.2.2.1, hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hx22_1]
    have hx23_7 : s7.getReg .x23 = word l := by
      rw [hregs7.2.2.2.2.2.2.2.2.2.1, hu6.get_ne (by decide), hu5.get_ne (by decide), hu4.get_ne (by decide),
          hu3.get_ne (by decide), hu2.get_ne (by decide), hx23_1]
    -- T2 = lam[i][l] * lam[j][l]
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_slot_addr regions 303 hpc7 (by decide) dec_77 dec_78 dec_79 (by decide)
      hc7.1 hc7.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_mat144_addr regions hpc8 (by decide) dec_80 dec_81 dec_82 dec_83 dec_84
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu8.get_ne (by decide), hc7.1]) (by rw [hu8.get_ne (by decide), hc7.2.1])
      (by rw [hu8.get_ne (by decide), hc7.2.2.1]) (by rw [hu8.get_ne (by decide), hx21_7])
      (by rw [hu8.get_ne (by decide), hx23_7])
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_mat144_addr regions hpc9 (by decide) dec_85 dec_86 dec_87 dec_88 dec_89
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hc7.1])
      (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hc7.2.1])
      (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hc7.2.2.1])
      (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hx22_7])
      (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hx23_7])
    obtain ⟨s11, r11, hpc11, hu11⟩ := exec_jal (regions := regions) (tgtIdx := 614) hpc10 (by decide) dec_90 (by decide)
    have hsli : 144 + 12 * i.val + l < NUM_SLOTS := by have := i.isLt; have := j.isLt; unfold NUM_SLOTS; omega
    have hslj : 144 + 12 * j.val + l < NUM_SLOTS := by have := j.isLt; unfold NUM_SLOTS; omega
    obtain ⟨s12, rmul2, hpc12, hregs12, hmem12, hmul12⟩ :=
      mul20_spec (dstSlot := 303) (aSlot := 144 + 12 * i.val + l) (bSlot := 144 + 12 * j.val + l)
        hv (by decide) hsli hslj (by have := i.isLt; have := j.isLt; omega) (by have := j.isLt; omega) (by decide)
        hpc11 (hu11.get_eq (by decide))
        (by rw [hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hc7.1])
        (by rw [hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_eq (by decide)])
        (by rw [hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_eq (by decide)])
        (by rw [hu11.get_ne (by decide), hu10.get_eq (by decide)])
    have hmem11_7 : ∀ a, s11.getMem a = s7.getMem a := fun a => by rw [hu11.2, hu10.2, hu9.2, hu8.2]
    have hT2_12 : readS20 s12.getMem (slotAddr s0 303) = st0.lam i lf * st0.lam j lf := by
      have ha : readS20 s11.getMem (slotAddr s0 (144 + 12 * i.val + l)) = st0.lam i lf := by
        rw [readS20_congr (fun _ _ => hmem11_7 _),
            hmem7.readS20_other hv.inMem (by decide) hsli (by have := i.isLt; have := j.isLt; omega),
            readS20_congr (fun _ _ => hmem6 _)]
        exact hLi lf hlj
      have hb : readS20 s11.getMem (slotAddr s0 (144 + 12 * j.val + l)) = st0.lam j lf := by
        rw [readS20_congr (fun _ _ => hmem11_7 _),
            hmem7.readS20_other hv.inMem (by decide) hslj (by have := j.isLt; omega),
            readS20_congr (fun _ _ => hmem6 _)]
        exact hLj lf hlj
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hp2_b
      exact (readS20_mul_of_modEq hmul12 (by rw [ha, hb]; exact le_of_lt hlo)
        (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    have hc12 : CoreRegs s0 k outBase inBase s12 :=
      ((((hc7.of_regUpdate hu8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs12
    -- T1 = T1 - T2
    obtain ⟨s13, r13, hpc13, hu13⟩ := exec_slot_addr regions 302 hpc12 (by decide) dec_91 dec_92 dec_93 (by decide)
      hc12.1 hc12.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hu14⟩ := exec_slot_addr regions 302 hpc13 (by decide) dec_94 dec_95 dec_96 (by decide)
      (by rw [hu13.get_ne (by decide), hc12.1]) (by rw [hu13.get_ne (by decide), hc12.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hu15⟩ := exec_slot_addr regions 303 hpc14 (by decide) dec_97 dec_98 dec_99 (by decide)
      (by rw [hu14.get_ne (by decide), hu13.get_ne (by decide), hc12.1])
      (by rw [hu14.get_ne (by decide), hu13.get_ne (by decide), hc12.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hu16⟩ := exec_jal (regions := regions) (tgtIdx := 566) hpc15 (by decide) dec_100 (by decide)
    obtain ⟨s17, b17, _, rsub, hpc17, hregs17, hmem17, hsub17⟩ :=
      sub20_spec (dstSlot := 302) (aSlot := 302) (bSlot := 303)
        hv (by decide) (by decide) (by decide) (by decide) hpc16 (hu16.get_eq (by decide))
        (by rw [hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_ne (by decide), hc12.1])
        (by rw [hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_eq (by decide)])
        (by rw [hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_eq (by decide)])
        (by rw [hu16.get_ne (by decide), hu15.get_eq (by decide)])
    have hmem16_12 : ∀ a, s16.getMem a = s12.getMem a := fun a => by rw [hu16.2, hu15.2, hu14.2, hu13.2]
    have hT1_17 : readS20 s17.getMem (slotAddr s0 302) = st0.d (l + 1) * S i j l - st0.lam i lf * st0.lam j lf := by
      have ha : readS20 s16.getMem (slotAddr s0 302) = st0.d (l + 1) * S i j l := by
        rw [readS20_congr (fun _ _ => hmem16_12 _), hmem12.readS20_other hv.inMem (by decide) (by decide) (by decide),
            readS20_congr (fun _ _ => hmem11_7 _), hT1_7]
      have hb : readS20 s16.getMem (slotAddr s0 303) = st0.lam i lf * st0.lam j lf :=
        (readS20_congr (fun _ _ => hmem16_12 _)).trans hT2_12
      have ⟨hlo, hhi⟩ := abs_le_pow_imp_half20 (by decide) hdiff_b
      exact (readS20_sub_of_u hsub17 (by rw [ha, hb]; exact le_of_lt hlo)
        (by rw [ha, hb]; exact hhi)).trans (by rw [ha, hb])
    have hc17 : CoreRegs s0 k outBase inBase s17 :=
      ((((hc12.of_regUpdate hu13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_leaf hregs17
    have hx21_17 : s17.getReg .x21 = word i.val := by
      rw [hregs17.2.2.2.2.2.2.2.1, hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide),
          hu13.get_ne (by decide), hregs12.2.2.2.2.2.2.2.1, hu11.get_ne (by decide), hu10.get_ne (by decide),
          hu9.get_ne (by decide), hu8.get_ne (by decide), hx21_7]
    have hx22_17 : s17.getReg .x22 = word j.val := by
      rw [hregs17.2.2.2.2.2.2.2.2.1, hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide),
          hu13.get_ne (by decide), hregs12.2.2.2.2.2.2.2.2.1, hu11.get_ne (by decide), hu10.get_ne (by decide),
          hu9.get_ne (by decide), hu8.get_ne (by decide), hx22_7]
    have hx23_17 : s17.getReg .x23 = word l := by
      rw [hregs17.2.2.2.2.2.2.2.2.2.1, hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide),
          hu13.get_ne (by decide), hregs12.2.2.2.2.2.2.2.2.2.1, hu11.get_ne (by decide), hu10.get_ne (by decide),
          hu9.get_ne (by decide), hu8.get_ne (by decide), hx23_7]
    -- T0 = sdiv20(T1, d[l])
    obtain ⟨s18, r18, hpc18, hu18⟩ := exec_slot_addr regions 301 hpc17 (by decide) dec_101 dec_102 dec_103 (by decide)
      hc17.1 hc17.2.2.1 (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hu19⟩ := exec_slot_addr regions 302 hpc18 (by decide) dec_104 dec_105 dec_106 (by decide)
      (by rw [hu18.get_ne (by decide), hc17.1]) (by rw [hu18.get_ne (by decide), hc17.2.2.1]) (by decide) (by decide) (by decide)
    obtain ⟨s20, r20, hpc20, hu20⟩ := exec_d_addr regions hpc19 (by decide) dec_107 dec_108 dec_109 (by decide) (by decide) (by decide)
      (by rw [hu19.get_ne (by decide), hu18.get_ne (by decide), hc17.1])
      (by rw [hu19.get_ne (by decide), hu18.get_ne (by decide), hc17.2.2.1])
      (by rw [hu19.get_ne (by decide), hu18.get_ne (by decide), hx23_17])
    obtain ⟨s21, r21, hpc21, hu21⟩ := exec_jal (regions := regions) (tgtIdx := 714) hpc20 (by decide) dec_110 (by decide)
    have hmem21_17 : ∀ a, s21.getMem a = s17.getMem a := fun a => by rw [hu21.2, hu20.2, hu19.2, hu18.2]
    have hmem_s_s17 : MemOnlySlots s0 [302, 303] s s17 :=
      (((MemOnlySlots.of_eq hmem6).trans (MemOnlySlots.of_slot (by simp) hmem7))
        |>.of_memEq hmem11_7 |>.trans (MemOnlySlots.of_slot (by simp) hmem12))
        |>.of_memEq hmem16_12 |>.trans (MemOnlySlots.of_slot (by simp) hmem17)
    have hT1_21 : readS20 s21.getMem (slotAddr s0 302) = st0.d (l + 1) * S i j l - st0.lam i lf * st0.lam j lf :=
      (readS20_congr (fun _ _ => hmem21_17 _)).trans hT1_17
    have hdl_21 : readS20 s21.getMem (slotAddr s0 (288 + l)) = st0.d l := by
      rw [readS20_congr (fun _ _ => hmem21_17 _)]
      exact (hmem_s_s17.readS20_not_mem hv.inMem (by have := j.isLt; unfold NUM_SLOTS; omega)
        (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact ⟨by decide, by have := j.isLt; omega⟩)).trans (hD l (by omega))
    have ⟨hdiff_lo, _⟩ := abs_le_pow_imp_half20 (by decide) hdiff_b
    obtain ⟨s22, rsdiv, hpc22, hregs22, hmem22, hT0_22⟩ :=
      sdiv20_spec (dstSlot := 301) (aSlot := 302) (bSlot := 288 + l)
        hv (by decide) (by decide) (by have := j.isLt; omega) (by decide) (by have := j.isLt; omega) (by decide)
        (by rw [hdl_21]; exact hd_pos l (by have := j.isLt; omega))
        (by rw [hT1_21]; exact hdiff_lo)
        (by rw [hT1_21, hdl_21]; exact hdvd)
        hpc21 (hu21.get_eq (by decide))
        (by rw [hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hc17.1])
        (by rw [hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hc17.2.2.1])
        (by rw [hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_eq (by decide)])
        (by rw [hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_eq (by decide)])
        (by rw [hu21.get_ne (by decide), hu20.get_eq (by decide)])
    have hT0_val : readS20 s22.getMem (slotAddr s0 301) = S i j (l + 1) := by
      rw [hT0_22, hT1_21, hdl_21, hSnext]
    obtain ⟨s23, r23, hpc23, hu23⟩ := exec_addi (regions := regions) hpc22 (by decide) dec_111
    obtain ⟨s24, r24, hpc24, hu24⟩ := exec_jal (regions := regions) (tgtIdx := 65) hpc23 (by decide) dec_112 (by decide)
    have hmem_s_s24 : MemOnlySlots s0 [301, 302, 303, 309, 310, 311] s s24 :=
      (((hmem_s_s17.subset (by simp)).of_memEq hmem21_17).trans (hmem22.subset (by simp))).of_memEq (fun a => by rw [hu24.2, hu23.2])
    have hc24 : CoreRegs s0 k outBase inBase s24 :=
      ((((((hc17.of_regUpdate hu18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_sdiv hregs22)
        |>.of_regUpdate hu23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        |>.of_regUpdate hu24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx21_24 : s24.getReg .x21 = word i.val := by
      rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hregs22.2.2.2.2.2.2.2.1,
          hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hx21_17]
    have hx22_24 : s24.getReg .x22 = word j.val := by
      rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hregs22.2.2.2.2.2.2.2.2.1,
          hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hx22_17]
    have hx23_24 : s24.getReg .x23 = word (l + 1) := by
      rw [hu24.get_ne (by decide), hu23.get_eq (by decide), hregs22.2.2.2.2.2.2.2.2.2.1,
          hu21.get_ne (by decide), hu20.get_ne (by decide), hu19.get_ne (by decide), hu18.get_ne (by decide), hx23_17,
          word_add_sext_one]
    have hdisj_lt301 : ∀ sl < 301, ∀ x ∈ [301, 302, 303, 309, 310, 311], x < NUM_SLOTS ∧ x ≠ sl := by
      intro sl hsl x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by omega⟩
    have hD24 : ∀ r ≤ j.val, readS20 s24.getMem (slotAddr s0 (288 + r)) = st0.d r := fun r hr =>
      (hmem_s_s24.readS20_not_mem hv.inMem (by have := j.isLt; unfold NUM_SLOTS; omega)
        (hdisj_lt301 _ (by have := j.isLt; omega))).trans (hD r hr)
    have hLi24 : ∀ r : Fin k, r.val < j.val → readS20 s24.getMem (slotAddr s0 (144 + 12 * i.val + r.val)) = st0.lam i r := fun r hr =>
      (hmem_s_s24.readS20_not_mem hv.inMem (by have := i.isLt; have := r.isLt; unfold NUM_SLOTS; omega)
        (hdisj_lt301 _ (by have := i.isLt; have := r.isLt; omega))).trans (hLi r hr)
    have hLj24 : ∀ r : Fin k, r.val < j.val → readS20 s24.getMem (slotAddr s0 (144 + 12 * j.val + r.val)) = st0.lam j r := fun r hr =>
      (hmem_s_s24.readS20_not_mem hv.inMem (by have := j.isLt; have := r.isLt; unfold NUM_SLOTS; omega)
        (hdisj_lt301 _ (by have := j.isLt; have := r.isLt; omega))).trans (hLj r hr)
    obtain ⟨fin, rrest, hpcF, hcF, hx21F, hx22F, hmemF, hT0F⟩ :=
      ih (l := l + 1) (by omega) hpc24 hc24 hx21_24 hx22_24 hx23_24 hD24 hLi24 hLj24
        ((readS20_congr (fun _ _ => by rw [hu24.2, hu23.2])).trans hT0_val)
    have rpart1 := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo rmul1
    have rpart2 := r8.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo rmul2
    have rpart3 := r13.thenDo r14 |>.thenDo r15 |>.thenDo r16 |>.thenDo rsub
    have rpart4 := r18.thenDo r19 |>.thenDo r20 |>.thenDo r21 |>.thenDo rsdiv |>.thenDo r23 |>.thenDo r24
    have rfull := (rpart1.thenDo rpart2 |>.thenDo rpart3 |>.thenDo rpart4).thenDo rrest
    exact ⟨fin, rfull.mono (by omega) (by omega), hpcF, hcF, hx21F, hx22F, hmem_s_s24.trans hmemF, hT0F⟩

/-- Complete specification of `init` (`25..136` -> `137`): populates `d[0..k]` and `lam[i][j]`,
establishing `StateMatchesLLL s0 k s' st0` and `LLLInv basis0 1 st0` with `x20 = 1`. -/
theorem init_spec {regions : MemoryRegions} {s0 k outBase inBase : Nat}
    {basis0 : Basis k} (hv : ScratchValid s0 regions) (hk1 : 1 ≤ k) (hk12 : k ≤ 12)
    (hdet : basis0.det ≠ 0) (hfit : EntriesFit 19 basis0)
    {s : State} (hpc : s.pc = pcAt 25)
    (hc : CoreRegs s0 k outBase inBase s)
    (hB_init : ∀ i t : Fin k, readS20 s.getMem (slotAddr s0 (12 * i.val + t.val)) = basis0 t i) :
    ∃ (st0 : LLLState k) (s' : State),
      BoundedRuns regions RiscvArtifact.image s s' 2100000000 2100000000 ∧
      s'.pc = pcAt 137 ∧
      CoreRegs s0 k outBase inBase s' ∧
      s'.getReg .x20 = word 1 ∧
      MemOnlyScratch s0 s s' ∧
      StateMatchesLLL s0 k s' st0 ∧
      LLLInv basis0 1 st0 := by
  obtain ⟨st0, bstar0, mu0, hB0_eq, hgs0, _, hinv0, S, hS0, hSrec, hSd, hSlam⟩ :=
    init_gs_exists hk1 hk12 basis0 hdet hfit
  have hB_fit : ∀ u t : Fin k, |st0.B u t| < (2 : Int) ^ 19 := by
    intro u t; rw [hB0_eq u t, abs_lt]; have := hfit t u; omega
  -- Set d[0] = 1 and x21 = 0
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_slot_addr regions 288 hpc (by decide) dec_25 dec_26 dec_27 (by decide)
    hc.1 hc.2.2.1 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_28
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_jal (regions := regions) (tgtIdx := 534) hpc2 (by decide) dec_29 (by decide)
  obtain ⟨s4, rset, hpc4, hregs4, hmem4, hd0_4⟩ :=
    set_i64_spec (dstSlot := 288) hv (by decide) (by decide) hpc3 (hu3.get_eq (by decide))
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hc.1])
      (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_eq (by decide)])
      (by rw [hu3.get_ne (by decide), hu2.get_eq (by decide), show s1.getReg .x0 = 0#64 from rfl])
  obtain ⟨s5, r5, hpc5, hu5⟩ := exec_addi (regions := regions) hpc4 (by decide) dec_30
  have hd0_val : readS20 s5.getMem (slotAddr s0 288) = st0.d 0 := by
    have h1 : ((0#64 : Word) + signExtend12 (1#12)).toInt = 1 := by decide
    rw [readS20_congr (fun _ _ => hu5.2 _), hd0_4, hgs0.d_zero]
    exact h1
  have hmem_s_s5 : MemOnlySlot s0 288 s s5 :=
    ((MemOnlySlot.of_eq (fun a => by rw [hu3.2, hu2.2, hu1.2])).trans hmem4).of_memEq hu5.2
  have hc5 : CoreRegs s0 k outBase inBase s5 :=
    ((((hc.of_regUpdate hu1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      |>.of_leaf hregs4)
      |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hx21_5 : s5.getReg .x21 = word 0 := by
    rw [hu5.get_eq (by decide), show s4.getReg .x0 = 0#64 from rfl]; decide
  have hB5 : ∀ u t : Fin k, readS20 s5.getMem (slotAddr s0 (12 * u.val + t.val)) = st0.B u t := fun u t => by
    rw [hmem_s_s5.readS20_other hv.inMem (by decide) (by have := u.isLt; have := t.isLt; unfold NUM_SLOTS; omega)
        (by have := u.isLt; have := t.isLt; omega), hB_init u t, hB0_eq u t]
  -- Inner loop `init_j` for fixed `i : Fin k`
  have hinit_j : ∀ (i : Fin k) (rem j : Nat) {s : State}, j + rem = i.val + 1 →
      s.pc = pcAt 33 → CoreRegs s0 k outBase inBase s →
      s.getReg .x21 = word i.val → s.getReg .x22 = word j →
      (∀ u t : Fin k, readS20 s.getMem (slotAddr s0 (12 * u.val + t.val)) = st0.B u t) →
      (∀ r ≤ (if j ≤ i.val then i.val else i.val + 1), readS20 s.getMem (slotAddr s0 (288 + r)) = st0.d r) →
      (∀ u v : Fin k, u.val < i.val → v < u → readS20 s.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) = st0.lam u v) →
      (∀ v : Fin k, v.val < j → v < i → readS20 s.getMem (slotAddr s0 (144 + 12 * i.val + v.val)) = st0.lam i v) →
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' (14000000 * rem + 1) (14000000 * rem + 1) ∧
        s'.pc = pcAt 134 ∧ CoreRegs s0 k outBase inBase s' ∧ s'.getReg .x21 = word i.val ∧
        MemOnlyScratch s0 s s' ∧
        (∀ u t : Fin k, readS20 s'.getMem (slotAddr s0 (12 * u.val + t.val)) = st0.B u t) ∧
        (∀ r ≤ i.val + 1, readS20 s'.getMem (slotAddr s0 (288 + r)) = st0.d r) ∧
        (∀ u v : Fin k, u.val < i.val + 1 → v < u → readS20 s'.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) = st0.lam u v) := by
    intro i rem
    induction rem with
    | zero =>
      intro j s hjr hpc hc hx21 hx22 hB hD hLprev hLi
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_blt (regions := regions) (tgtIdx := 134) hpc (by decide) dec_33 (by decide)
      have hlt : BitVec.slt (s.getReg .x21) (s.getReg .x22) = true := by
        rw [hx21, hx22, bv64_slt_word_iff (by have := i.isLt; omega) (by have := i.isLt; omega)]; simp; omega
      rw [if_pos hlt] at hpc1
      have hjgt : ¬(j ≤ i.val) := by omega
      refine ⟨s1, r1.mono (by omega) (by omega), hpc1, hc.of_regEq hrg1, (hrg1 .x21).trans hx21,
        MemOnlyScratch.of_memEq hme1,
        fun u t => (readS20_congr (fun _ _ => hme1 _)).trans (hB u t),
        fun r hr => (readS20_congr (fun _ _ => hme1 _)).trans (hD r (by rw [if_neg hjgt]; exact hr)),
        fun u v hu hv => ?_⟩
      rw [readS20_congr (fun _ _ => hme1 _)]
      by_cases hui : u.val < i.val
      · exact hLprev u v hui hv
      · have heq : u = i := Fin.ext (by omega)
        rw [heq] at hv ⊢; exact hLi v (by change v.val < i.val at hv; omega) hv
    | succ rem ih =>
      intro j s hjr hpc hc hx21 hx22 hB hD hLprev hLi
      have hji_nat : j ≤ i.val := by omega
      let jf : Fin k := ⟨j, by have := i.isLt; omega⟩
      have hji : jf ≤ i := hji_nat
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_blt (regions := regions) (tgtIdx := 134) hpc (by decide) dec_33 (by decide)
      have hnotlt : ¬BitVec.slt (s.getReg .x21) (s.getReg .x22) = true := by
        rw [hx21, hx22, bv64_slt_word_iff (by have := i.isLt; omega) (by have := i.isLt; omega)]; simp; omega
      rw [if_neg hnotlt] at hpc1
      have hc1 := hc.of_regEq hrg1
      -- zero20(T0=301), x23 = 0
      obtain ⟨s2, r2, hpc2, hu2⟩ := exec_slot_addr regions 301 hpc1 (by decide) dec_34 dec_35 dec_36 (by decide)
        hc1.1 hc1.2.2.1 (by decide) (by decide) (by decide)
      obtain ⟨s3, r3, hpc3, hu3⟩ := exec_jal (regions := regions) (tgtIdx := 528) hpc2 (by decide) dec_37 (by decide)
      obtain ⟨s4, rz, hpc4, hregs4, hmem4, _, hT0_4⟩ :=
        zero20_spec (dstSlot := 301) hv (by decide) (by decide) hpc3 (hu3.get_eq (by decide))
          (by rw [hu3.get_ne (by decide), hu2.get_ne (by decide), hc1.1])
          (by rw [hu3.get_ne (by decide), hu2.get_eq (by decide)])
      obtain ⟨s5, r5, hpc5, hu5⟩ := exec_addi (regions := regions) hpc4 (by decide) dec_38
      have hmem_s_s5 : MemOnlySlot s0 301 s s5 :=
        ((MemOnlySlot.of_eq (fun a => by rw [hu3.2, hu2.2, hme1])).trans hmem4).of_memEq hu5.2
      have hc5 : CoreRegs s0 k outBase inBase s5 :=
        (((hc1.of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_leaf hregs4)
          |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx21_5 : s5.getReg .x21 = word i.val := by
        rw [hu5.get_ne (by decide), hregs4.2.2.2.2.2.2.2.1, hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x21, hx21]
      have hx22_5 : s5.getReg .x22 = word j := by
        rw [hu5.get_ne (by decide), hregs4.2.2.2.2.2.2.2.2.1, hu3.get_ne (by decide), hu2.get_ne (by decide), hrg1 .x22, hx22]
      have hx23_5 : s5.getReg .x23 = word 0 := by
        rw [hu5.get_eq (by decide), show s4.getReg .x0 = 0#64 from rfl]; decide
      have hB5 : ∀ u t : Fin k, readS20 s5.getMem (slotAddr s0 (12 * u.val + t.val)) = st0.B u t := fun u t =>
        (hmem_s_s5.readS20_other hv.inMem (by decide) (by have := u.isLt; have := t.isLt; unfold NUM_SLOTS; omega)
          (by have := u.isLt; have := t.isLt; omega)).trans (hB u t)
      have hT0_5 : readS20 s5.getMem (slotAddr s0 301) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < 0), st0.B i r * st0.B jf r := by
        rw [readS20_congr (fun _ _ => hu5.2 _), hT0_4]; simp
      -- init_dot_loop
      obtain ⟨s6, rdot, hpc6, hc6, hx21_6, hx22_6, hmem6, hT0_6⟩ :=
        init_dot_loop hv hk12 hB_fit i jf k (t := 0) (by omega) hpc5 hc5 hx21_5 hx22_5 hx23_5 hB5 hT0_5
      obtain ⟨s7, r7, hpc7, hu7⟩ := exec_addi (regions := regions) hpc6 (by decide) dec_64
      have hmem_s_s7 : MemOnlySlots s0 [301, 302] s s7 :=
        ((MemOnlySlots.of_slot (by simp) hmem_s_s5).trans hmem6).of_memEq hu7.2
      have hc7 : CoreRegs s0 k outBase inBase s7 :=
        hc6.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx21_7 : s7.getReg .x21 = word i.val := by rw [hu7.get_ne (by decide), hx21_6]
      have hx22_7 : s7.getReg .x22 = word j := by rw [hu7.get_ne (by decide), hx22_6]
      have hx23_7 : s7.getReg .x23 = word 0 := by rw [hu7.get_eq (by decide), show s6.getReg .x0 = 0#64 from rfl]; decide
      have hdisj2 : ∀ sl < 301, ∀ x ∈ [301, 302], x < NUM_SLOTS ∧ x ≠ sl := by
        intro sl hsl x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨by decide, by omega⟩
      have hD7 : ∀ r ≤ jf.val, readS20 s7.getMem (slotAddr s0 (288 + r)) = st0.d r := fun r hr =>
        (hmem_s_s7.readS20_not_mem hv.inMem (by have := jf.isLt; unfold NUM_SLOTS; omega)
          (hdisj2 _ (by have := jf.isLt; omega))).trans (hD r (by rw [if_pos hji_nat]; exact hr.trans hji_nat))
      have hLi7 : ∀ r : Fin k, r.val < jf.val → readS20 s7.getMem (slotAddr s0 (144 + 12 * i.val + r.val)) = st0.lam i r := fun r hr =>
        (hmem_s_s7.readS20_not_mem hv.inMem (by have := i.isLt; have := r.isLt; unfold NUM_SLOTS; omega)
          (hdisj2 _ (by have := i.isLt; have := r.isLt; omega))).trans (hLi r hr (by change r.val < i.val; omega))
      have hLj7 : ∀ r : Fin k, r.val < jf.val → readS20 s7.getMem (slotAddr s0 (144 + 12 * jf.val + r.val)) = st0.lam jf r := by
        intro r hr
        rw [hmem_s_s7.readS20_not_mem hv.inMem (by have := jf.isLt; have := r.isLt; unfold NUM_SLOTS; omega)
          (hdisj2 _ (by have := jf.isLt; have := r.isLt; omega))]
        by_cases hjlt : j < i.val
        · exact hLprev jf r hjlt hr
        · have heq : jf = i := Fin.ext (by dsimp only [jf]; omega)
          rw [heq]; exact hLi r hr (by change r.val < i.val; omega)
      -- init_l_loop
      obtain ⟨s8, rl, hpc8, hc8, hx21_8, hx22_8, hmem8, hT0_8⟩ :=
        init_l_loop hv hk12 hgs0.d_pos hSrec i jf hji jf.val (l := 0) (by omega) hpc7 hc7 hx21_7 hx22_7 hx23_7
          hD7 hLi7 hLj7 ((readS20_congr (fun _ _ => hu7.2 _)).trans (hT0_6.trans (hS0 i jf hji).symm))
      have hmem_s_s8 : MemOnlySlots s0 [301, 302, 303, 309, 310, 311] s s8 :=
        (hmem_s_s7.subset (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl <;> simp)).trans hmem8
      have hdisj6 : ∀ sl < 301, ∀ x ∈ [301, 302, 303, 309, 310, 311], x < NUM_SLOTS ∧ x ≠ sl := by
        intro sl hsl x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by omega⟩
      -- Branch at 113: `beq x22, x21, init_store_d [124]`
      obtain ⟨s9, r9, hpc9, hrg9, hme9⟩ := exec_beq (regions := regions) (tgtIdx := 124) hpc8 (by decide) dec_113 (by decide)
      have hc9 := hc8.of_regEq hrg9
      have hx21_9 : s9.getReg .x21 = word i.val := (hrg9 .x21).trans hx21_8
      have hx22_9 : s9.getReg .x22 = word j := (hrg9 .x22).trans hx22_8
      -- Store either lam[i][j] (if j < i) or d[i+1] (if j = i), landing at 132
      have hstore : ∃ s10, BoundedRuns regions RiscvArtifact.image s9 s10 150 150 ∧
          s10.pc = pcAt 132 ∧ CoreRegs s0 k outBase inBase s10 ∧
          s10.getReg .x21 = word i.val ∧ s10.getReg .x22 = word j ∧
          MemOnlyScratch s0 s9 s10 ∧
          (∀ u t : Fin k, readS20 s10.getMem (slotAddr s0 (12 * u.val + t.val)) = st0.B u t) ∧
          (∀ r ≤ (if j + 1 ≤ i.val then i.val else i.val + 1), readS20 s10.getMem (slotAddr s0 (288 + r)) = st0.d r) ∧
          (∀ u v : Fin k, u.val < i.val → v < u → readS20 s10.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) = st0.lam u v) ∧
          (∀ v : Fin k, v.val < j + 1 → v < i → readS20 s10.getMem (slotAddr s0 (144 + 12 * i.val + v.val)) = st0.lam i v) := by
        by_cases hjeq : j = i.val
        · have hbeq : s8.getReg .x22 = s8.getReg .x21 := by rw [hx22_8, hx21_8]; dsimp only [jf]; rw [hjeq]
          rw [if_pos hbeq] at hpc9
          obtain ⟨sa, ra, hpca, hua⟩ := exec_addi (regions := regions) hpc9 (by decide) dec_124
          obtain ⟨sb, rb, hpcb, hub⟩ := exec_d_addr regions hpca (by decide) dec_125 dec_126 dec_127 (by decide) (by decide) (by decide)
            (by rw [hua.get_ne (by decide), hc9.1]) (by rw [hua.get_ne (by decide), hc9.2.2.1])
            (by rw [hua.get_eq (by decide), hx21_9, word_add_sext_one])
          obtain ⟨sc, rc, hpcc, huc⟩ := exec_slot_addr regions 301 hpcb (by decide) dec_128 dec_129 dec_130 (by decide)
            (by rw [hub.get_ne (by decide), hua.get_ne (by decide), hc9.1])
            (by rw [hub.get_ne (by decide), hua.get_ne (by decide), hc9.2.2.1]) (by decide) (by decide) (by decide)
          obtain ⟨sd, rd, hpcd, hud⟩ := exec_jal (regions := regions) (tgtIdx := 542) hpcc (by decide) dec_131 (by decide)
          have hdi1_N : 288 + (i.val + 1) < NUM_SLOTS := by have := i.isLt; unfold NUM_SLOTS; omega
          obtain ⟨se, rcp, hpce, hregse, hmeme, _, hval_e⟩ :=
            copy20_spec (dstSlot := 288 + (i.val + 1)) (srcSlot := 301) hv hdi1_N (by decide) (by decide) hpcd (hud.get_eq (by decide))
              (by rw [hud.get_ne (by decide), huc.get_ne (by decide), hub.get_ne (by decide), hua.get_ne (by decide), hc9.1])
              (by rw [hud.get_ne (by decide), huc.get_ne (by decide), hub.get_eq (by decide)])
              (by rw [hud.get_ne (by decide), huc.get_eq (by decide)])
          have hmem_s9_se : MemOnlySlot s0 (288 + (i.val + 1)) s9 se :=
            (MemOnlySlot.of_eq (fun a => by rw [hud.2, huc.2, hub.2, hua.2])).trans hmeme
          have hdi1_val : readS20 se.getMem (slotAddr s0 (288 + (i.val + 1))) = st0.d (i.val + 1) := by
            rw [hval_e, readS20_congr (fun _ _ => by rw [hud.2, huc.2, hub.2, hua.2, hme9]), hT0_8]
            have hjeqf : jf = i := Fin.ext hjeq
            rw [hjeqf]; exact hSd i
          refine ⟨se, (ra.thenDo rb |>.thenDo rc |>.thenDo rd |>.thenDo rcp).mono (by omega) (by omega),
            hpce,
            ((((hc9.of_regUpdate hua (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              |>.of_regUpdate hub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              |>.of_regUpdate huc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              |>.of_regUpdate hud (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              |>.of_leaf hregse,
            by rw [hregse.2.2.2.2.2.2.2.1, hud.get_ne (by decide), huc.get_ne (by decide), hub.get_ne (by decide), hua.get_ne (by decide), hx21_9],
            by rw [hregse.2.2.2.2.2.2.2.2.1, hud.get_ne (by decide), huc.get_ne (by decide), hub.get_ne (by decide), hua.get_ne (by decide), hx22_9],
            MemOnlyScratch.of_slot hdi1_N hmem_s9_se,
            fun u t => by
              rw [hmem_s9_se.readS20_other hv.inMem hdi1_N (by have := u.isLt; have := t.isLt; unfold NUM_SLOTS; omega)
                  (by have := u.isLt; have := t.isLt; omega), readS20_congr (fun _ _ => hme9 _)]
              exact (hmem_s_s8.readS20_not_mem hv.inMem (by have := u.isLt; have := t.isLt; unfold NUM_SLOTS; omega)
                (hdisj6 _ (by have := u.isLt; have := t.isLt; omega))).trans (hB u t),
            fun r hr => by
              rw [if_neg (by omega)] at hr
              by_cases hreq : r = i.val + 1
              · rw [hreq]; exact hdi1_val
              · rw [hmem_s9_se.readS20_other hv.inMem hdi1_N (by have := i.isLt; unfold NUM_SLOTS; omega) (by omega),
                    readS20_congr (fun _ _ => hme9 _)]
                exact (hmem_s_s8.readS20_not_mem hv.inMem (by have := i.isLt; unfold NUM_SLOTS; omega)
                  (hdisj6 _ (by have := i.isLt; omega))).trans (hD r (by rw [if_pos hji_nat]; omega)),
            fun u v hu hv' => by
              rw [hmem_s9_se.readS20_other hv.inMem hdi1_N (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
                  (by have := u.isLt; have := v.isLt; omega), readS20_congr (fun _ _ => hme9 _)]
              exact (hmem_s_s8.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
                (hdisj6 _ (by have := u.isLt; have := v.isLt; omega))).trans (hLprev u v hu hv'),
            fun v hv1 hv2 => by
              rw [hmem_s9_se.readS20_other hv.inMem hdi1_N (by have := i.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
                  (by have := i.isLt; have := v.isLt; omega), readS20_congr (fun _ _ => hme9 _)]
              exact (hmem_s_s8.readS20_not_mem hv.inMem (by have := i.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
                (hdisj6 _ (by have := i.isLt; have := v.isLt; omega))).trans (hLi v (by change v.val < i.val at hv2; omega) hv2)⟩
        · have hbne : s8.getReg .x22 ≠ s8.getReg .x21 := by
            rw [hx22_8, hx21_8]; intro h; apply hjeq
            have := congrArg BitVec.toNat h
            unfold word at this; simp only [BitVec.toNat_ofNat] at this
            rw [Nat.mod_eq_of_lt (by have := i.isLt; omega), Nat.mod_eq_of_lt (by have := i.isLt; omega)] at this
            exact this
          rw [if_neg hbne] at hpc9
          obtain ⟨sa, ra, hpca, hua⟩ := exec_mat144_addr regions hpc9 (by decide) dec_114 dec_115 dec_116 dec_117 dec_118
            (by decide) (by decide) (by decide) (by decide) hc9.1 hc9.2.1 hc9.2.2.1 hx21_9 hx22_9
          obtain ⟨sb, rb, hpcb, hub⟩ := exec_slot_addr regions 301 hpca (by decide) dec_119 dec_120 dec_121 (by decide)
            (by rw [hua.get_ne (by decide), hc9.1]) (by rw [hua.get_ne (by decide), hc9.2.2.1]) (by decide) (by decide) (by decide)
          obtain ⟨sc, rc, hpcc, huc⟩ := exec_jal (regions := regions) (tgtIdx := 542) hpcb (by decide) dec_122 (by decide)
          have hlam_N : 144 + 12 * i.val + j < NUM_SLOTS := by have := i.isLt; unfold NUM_SLOTS; omega
          obtain ⟨sd, rcp, hpcd, hregsd, hmemd, _, hval_d⟩ :=
            copy20_spec (dstSlot := 144 + 12 * i.val + j) (srcSlot := 301) hv hlam_N (by decide) (by decide) hpcc (huc.get_eq (by decide))
              (by rw [huc.get_ne (by decide), hub.get_ne (by decide), hua.get_ne (by decide), hc9.1])
              (by rw [huc.get_ne (by decide), hub.get_ne (by decide), hua.get_eq (by decide)])
              (by rw [huc.get_ne (by decide), hub.get_eq (by decide)])
          obtain ⟨se, re, hpce, hue⟩ := exec_jal (regions := regions) (tgtIdx := 132) hpcd (by decide) dec_123 (by decide)
          have hmem_s9_se : MemOnlySlot s0 (144 + 12 * i.val + j) s9 se :=
            ((MemOnlySlot.of_eq (fun a => by rw [huc.2, hub.2, hua.2])).trans hmemd).of_memEq hue.2
          have hlam_val : readS20 se.getMem (slotAddr s0 (144 + 12 * i.val + j)) = st0.lam i jf := by
            rw [readS20_congr (fun _ _ => hue.2 _), hval_d,
                readS20_congr (fun _ _ => by rw [huc.2, hub.2, hua.2, hme9]), hT0_8]
            exact hSlam i jf (by change j < i.val; omega)
          refine ⟨se, (ra.thenDo rb |>.thenDo rc |>.thenDo rcp |>.thenDo re).mono (by omega) (by omega),
            hpce,
            ((((hc9.of_regUpdate hua (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              |>.of_regUpdate hub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              |>.of_regUpdate huc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              |>.of_leaf hregsd)
              |>.of_regUpdate hue (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            by rw [hue.get_ne (by decide), hregsd.2.2.2.2.2.2.2.1, huc.get_ne (by decide), hub.get_ne (by decide), hua.get_ne (by decide), hx21_9],
            by rw [hue.get_ne (by decide), hregsd.2.2.2.2.2.2.2.2.1, huc.get_ne (by decide), hub.get_ne (by decide), hua.get_ne (by decide), hx22_9],
            MemOnlyScratch.of_slot hlam_N hmem_s9_se,
            fun u t => by
              rw [hmem_s9_se.readS20_other hv.inMem hlam_N (by have := u.isLt; have := t.isLt; unfold NUM_SLOTS; omega)
                  (by have := u.isLt; have := t.isLt; omega), readS20_congr (fun _ _ => hme9 _)]
              exact (hmem_s_s8.readS20_not_mem hv.inMem (by have := u.isLt; have := t.isLt; unfold NUM_SLOTS; omega)
                (hdisj6 _ (by have := u.isLt; have := t.isLt; omega))).trans (hB u t),
            fun r hr => by
              rw [if_pos (by omega)] at hr
              rw [hmem_s9_se.readS20_other hv.inMem hlam_N (by have := i.isLt; unfold NUM_SLOTS; omega)
                  (by have := i.isLt; omega), readS20_congr (fun _ _ => hme9 _)]
              exact (hmem_s_s8.readS20_not_mem hv.inMem (by have := i.isLt; unfold NUM_SLOTS; omega)
                (hdisj6 _ (by have := i.isLt; omega))).trans (hD r (by rw [if_pos hji_nat]; exact hr)),
            fun u v hu hv' => by
              rw [hmem_s9_se.readS20_other hv.inMem hlam_N (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
                  (by have := u.isLt; have := v.isLt; omega), readS20_congr (fun _ _ => hme9 _)]
              exact (hmem_s_s8.readS20_not_mem hv.inMem (by have := u.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
                (hdisj6 _ (by have := u.isLt; have := v.isLt; omega))).trans (hLprev u v hu hv'),
            fun v hv1 hv2 => by
              by_cases hveq : v.val = j
              · have : v = jf := Fin.ext hveq; rw [this]; exact hlam_val
              · rw [hmem_s9_se.readS20_other hv.inMem hlam_N (by have := i.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
                    (by omega), readS20_congr (fun _ _ => hme9 _)]
                exact (hmem_s_s8.readS20_not_mem hv.inMem (by have := i.isLt; have := v.isLt; unfold NUM_SLOTS; omega)
                  (hdisj6 _ (by have := i.isLt; have := v.isLt; omega))).trans (hLi v (by omega) hv2)⟩
      obtain ⟨s10, r10, hpc10, hc10, hx21_10, hx22_10, hmem10, hB10, hD10, hLprev10, hLi10⟩ := hstore
      obtain ⟨s11, r11, hpc11, hu11⟩ := exec_addi (regions := regions) hpc10 (by decide) dec_132
      obtain ⟨s12, r12, hpc12, hu12⟩ := exec_jal (regions := regions) (tgtIdx := 33) hpc11 (by decide) dec_133 (by decide)
      have hmem12_10 : ∀ a, s12.getMem a = s10.getMem a := fun a => by rw [hu12.2, hu11.2]
      have hmem_s_s12 : MemOnlyScratch s0 s s12 :=
        ((MemOnlyScratch.of_slots (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) hmem_s_s8).trans
          ((MemOnlyScratch.of_memEq hme9).trans hmem10)).trans (MemOnlyScratch.of_memEq hmem12_10)
      have hc12 : CoreRegs s0 k outBase inBase s12 :=
        (hc10.of_regUpdate hu11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx21_12 : s12.getReg .x21 = word i.val := by rw [hu12.get_ne (by decide), hu11.get_ne (by decide), hx21_10]
      have hx22_12 : s12.getReg .x22 = word (j + 1) := by rw [hu12.get_ne (by decide), hu11.get_eq (by decide), hx22_10, word_add_sext_one]
      obtain ⟨fin, rrest, hpcF, hcF, hx21F, hmemF, hBF, hDF, hLF⟩ :=
        ih (j + 1) (by omega) hpc12 hc12 hx21_12 hx22_12
          (fun u t => (readS20_congr (fun _ _ => hmem12_10 _)).trans (hB10 u t))
          (fun r hr => (readS20_congr (fun _ _ => hmem12_10 _)).trans (hD10 r hr))
          (fun u v hu hv => (readS20_congr (fun _ _ => hmem12_10 _)).trans (hLprev10 u v hu hv))
          (fun v hv1 hv2 => (readS20_congr (fun _ _ => hmem12_10 _)).trans (hLi10 v hv1 hv2))
      have rpre := r1.thenDo r2 |>.thenDo r3 |>.thenDo rz |>.thenDo r5
      have rmid := rpre.thenDo rdot |>.thenDo r7 |>.thenDo rl |>.thenDo r9 |>.thenDo r10 |>.thenDo r11 |>.thenDo r12
      exact ⟨fin, (rmid.thenDo rrest).mono (by have := jf.isLt; omega) (by have := jf.isLt; omega), hpcF, hcF, hx21F,
        hmem_s_s12.trans hmemF, hBF, hDF, hLF⟩
  -- Outer loop `init_i` (`rem` from `k` down to `0`)
  have hinit_i : ∀ (rem i : Nat) {s : State}, i + rem = k →
      s.pc = pcAt 31 → CoreRegs s0 k outBase inBase s → s.getReg .x21 = word i →
      (∀ u t : Fin k, readS20 s.getMem (slotAddr s0 (12 * u.val + t.val)) = st0.B u t) →
      (∀ r ≤ i, readS20 s.getMem (slotAddr s0 (288 + r)) = st0.d r) →
      (∀ u v : Fin k, u.val < i → v < u → readS20 s.getMem (slotAddr s0 (144 + 12 * u.val + v.val)) = st0.lam u v) →
      ∃ s', BoundedRuns regions RiscvArtifact.image s s' (170000000 * rem + 1) (170000000 * rem + 1) ∧
        s'.pc = pcAt 136 ∧ CoreRegs s0 k outBase inBase s' ∧ MemOnlyScratch s0 s s' ∧
        StateMatchesLLL s0 k s' st0 := by
    intro rem
    induction rem with
    | zero =>
      intro i s hir hpc hc hx21 hB hD hL
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 136) hpc (by decide) dec_31 (by decide)
      have hge : BitVec.slt (s.getReg .x21) (s.getReg .x9) = false := by
        rw [hx21, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp; omega
      rw [if_pos hge] at hpc1
      exact ⟨s1, r1.mono (by omega) (by omega), hpc1, hc.of_regEq hrg1, MemOnlyScratch.of_memEq hme1,
        { match_B := fun u t => (readS20_congr (fun _ _ => hme1 _)).trans (hB u t)
          match_lam := fun u v hv => (readS20_congr (fun _ _ => hme1 _)).trans (hL u v (by have := u.isLt; omega) hv)
          match_d := fun r hr => (readS20_congr (fun _ _ => hme1 _)).trans (hD r (by omega)) }⟩
    | succ rem ih =>
      intro i s hir hpc hc hx21 hB hD hL
      have hik : i < k := by omega
      let ifin : Fin k := ⟨i, hik⟩
      obtain ⟨s1, r1, hpc1, hrg1, hme1⟩ := exec_bge (regions := regions) (tgtIdx := 136) hpc (by decide) dec_31 (by decide)
      have hlt : BitVec.slt (s.getReg .x21) (s.getReg .x9) = true := by
        rw [hx21, hc.2.2.2.1, bv64_slt_word_iff (by omega) (by omega)]; simp [hik]
      rw [if_neg (by rw [hlt]; decide)] at hpc1
      obtain ⟨s2, r2, hpc2, hu2⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_32
      have hc2 : CoreRegs s0 k outBase inBase s2 :=
        (hc.of_regEq hrg1).of_regUpdate hu2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx21_2 : s2.getReg .x21 = word i := by rw [hu2.get_ne (by decide), hrg1 .x21, hx21]
      have hx22_2 : s2.getReg .x22 = word 0 := by rw [hu2.get_eq (by decide), show s1.getReg .x0 = 0#64 from rfl]; decide
      have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [hu2.2, hme1]
      obtain ⟨s3, rj, hpc3, hc3, hx21_3, hmem3, hB3, hD3, hL3⟩ :=
        hinit_j ifin (i + 1) 0 (by dsimp only [ifin]; omega) hpc2 hc2 hx21_2 hx22_2
          (fun u t => (readS20_congr (fun _ _ => hmem2 _)).trans (hB u t))
          (fun r hr => (readS20_congr (fun _ _ => hmem2 _)).trans (hD r (by dsimp only [ifin] at hr; simp at hr; exact hr)))
          (fun u v hu hv => (readS20_congr (fun _ _ => hmem2 _)).trans (hL u v hu hv))
          (fun v hv _ => by omega)
      obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_134
      obtain ⟨s5, r5, hpc5, hu5⟩ := exec_jal (regions := regions) (tgtIdx := 31) hpc4 (by decide) dec_135 (by decide)
      have hmem5_3 : ∀ a, s5.getMem a = s3.getMem a := fun a => by rw [hu5.2, hu4.2]
      have hc5 : CoreRegs s0 k outBase inBase s5 :=
        (hc3.of_regUpdate hu4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          |>.of_regUpdate hu5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hx21_5 : s5.getReg .x21 = word (i + 1) := by
        rw [hu5.get_ne (by decide), hu4.get_eq (by decide), hx21_3, word_add_sext_one]
      have hmem_s_s5 : MemOnlyScratch s0 s s5 :=
        ((MemOnlyScratch.of_memEq hmem2).trans hmem3).trans (MemOnlyScratch.of_memEq hmem5_3)
      obtain ⟨fin, rrest, hpcF, hcF, hmemF, hmatF⟩ :=
        ih (i + 1) (by omega) hpc5 hc5 hx21_5
          (fun u t => (readS20_congr (fun _ _ => hmem5_3 _)).trans (hB3 u t))
          (fun r hr => (readS20_congr (fun _ _ => hmem5_3 _)).trans (hD3 r hr))
          (fun u v hu hv => (readS20_congr (fun _ _ => hmem5_3 _)).trans (hL3 u v hu hv))
      have rstep := r1.thenDo r2 |>.thenDo rj |>.thenDo r4 |>.thenDo r5
      exact ⟨fin, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, hcF, hmem_s_s5.trans hmemF, hmatF⟩
  obtain ⟨s6, ri, hpc6, hc6, hmem6, hmat6⟩ :=
    hinit_i k 0 (by omega) hpc5 hc5 hx21_5 hB5
      (fun r hr => by have hr0 : r = 0 := (by omega); rw [hr0]; exact hd0_val)
      (fun _ _ h _ => by omega)
  obtain ⟨s7, r7, hpc7, hu7⟩ := exec_addi (regions := regions) hpc6 (by decide) dec_136
  have hx20_7 : s7.getReg .x20 = word 1 := by
    rw [hu7.get_eq (by decide), show s6.getReg .x0 = 0#64 from rfl]; decide
  have rpre := r1.thenDo r2 |>.thenDo r3 |>.thenDo rset |>.thenDo r5
  exact ⟨st0, s7, (rpre.thenDo ri |>.thenDo r7).mono (by omega) (by omega), hpc7,
    hc6.of_regUpdate hu7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hx20_7,
    ((MemOnlyScratch.of_slot (by decide) hmem_s_s5).trans hmem6).trans (MemOnlyScratch.of_memEq hu7.2),
    hmat6.of_memEq hu7.2, hinv0⟩

end HermiteSVP.LLL12
