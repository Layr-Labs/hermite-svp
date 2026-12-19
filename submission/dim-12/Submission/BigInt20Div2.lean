import Submission.BigInt20Udiv

namespace HermiteSVP.LLL12

open Riscv RiscvZkvm.Rv64

-- ============================================================================
-- Helpers for 2nd-level subroutines (`sdiv20` @714, `rdiv20` @743)
-- ============================================================================

/-- Registers preserved by `sdiv20` and `rdiv20`: all `LeafRegsPreserved` except `s8 (x24)` and `s11 (x27)`. -/
def SdivRegsPreserved (s1 s2 : State) : Prop :=
  s2.getReg .x3 = s1.getReg .x3 ∧
  s2.getReg .x4 = s1.getReg .x4 ∧
  s2.getReg .x8 = s1.getReg .x8 ∧
  s2.getReg .x9 = s1.getReg .x9 ∧
  s2.getReg .x18 = s1.getReg .x18 ∧
  s2.getReg .x19 = s1.getReg .x19 ∧
  s2.getReg .x20 = s1.getReg .x20 ∧
  s2.getReg .x21 = s1.getReg .x21 ∧
  s2.getReg .x22 = s1.getReg .x22 ∧
  s2.getReg .x23 = s1.getReg .x23 ∧
  s2.getReg .x25 = s1.getReg .x25 ∧
  s2.getReg .x26 = s1.getReg .x26

theorem SdivRegsPreserved.refl (s : State) : SdivRegsPreserved s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SdivRegsPreserved.trans {s1 s2 s3 : State}
    (h1 : SdivRegsPreserved s1 s2) (h2 : SdivRegsPreserved s2 s3) :
    SdivRegsPreserved s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2⟩

theorem LeafRegsPreserved.toSdiv {s1 s2 : State} (h : LeafRegsPreserved s1 s2) :
    SdivRegsPreserved s1 s2 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

def isSdivSaved : Reg → Bool
  | .x3 | .x4 | .x8 | .x9 | .x18 | .x19 | .x20 | .x21
  | .x22 | .x23 | .x25 | .x26 => true
  | _ => false

theorem SdivRegsPreserved.of_regUpdate {s0 s1 s2 : State} {rd : Reg} {val : Word}
    (hpre : SdivRegsPreserved s0 s1) (hupd : RegUpdate s1 s2 rd val)
    (hscratch : isSdivSaved rd = false) : SdivRegsPreserved s0 s2 := by
  have hne : ∀ r, isSdivSaved r = true → r ≠ rd := by
    intro r hr heq; subst heq; simp [hr] at hscratch
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hupd.get_ne (hne .x3 rfl)]; exact hpre.1
  · rw [hupd.get_ne (hne .x4 rfl)]; exact hpre.2.1
  · rw [hupd.get_ne (hne .x8 rfl)]; exact hpre.2.2.1
  · rw [hupd.get_ne (hne .x9 rfl)]; exact hpre.2.2.2.1
  · rw [hupd.get_ne (hne .x18 rfl)]; exact hpre.2.2.2.2.1
  · rw [hupd.get_ne (hne .x19 rfl)]; exact hpre.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x20 rfl)]; exact hpre.2.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x21 rfl)]; exact hpre.2.2.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x22 rfl)]; exact hpre.2.2.2.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x23 rfl)]; exact hpre.2.2.2.2.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x25 rfl)]; exact hpre.2.2.2.2.2.2.2.2.2.2.1
  · rw [hupd.get_ne (hne .x26 rfl)]; exact hpre.2.2.2.2.2.2.2.2.2.2.2

theorem SdivRegsPreserved.of_regEq {s0 s1 s2 : State}
    (hpre : SdivRegsPreserved s0 s1) (heq : ∀ r, s2.getReg r = s1.getReg r) :
    SdivRegsPreserved s0 s2 :=
  ⟨(heq _).trans hpre.1, (heq _).trans hpre.2.1, (heq _).trans hpre.2.2.1,
   (heq _).trans hpre.2.2.2.1, (heq _).trans hpre.2.2.2.2.1, (heq _).trans hpre.2.2.2.2.2.1,
   (heq _).trans hpre.2.2.2.2.2.2.1, (heq _).trans hpre.2.2.2.2.2.2.2.1,
   (heq _).trans hpre.2.2.2.2.2.2.2.2.1, (heq _).trans hpre.2.2.2.2.2.2.2.2.2.1,
   (heq _).trans hpre.2.2.2.2.2.2.2.2.2.2.1, (heq _).trans hpre.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Collapses the 3-instruction `slot_addr_imm rd slot` idiom into a single `RegUpdate`. -/
theorem exec_slot_addr (regions : MemoryRegions) {s : State} {idx s0 : Nat} (slot : Nat) {rd : Reg} {imm : BitVec 12}
    (hpc : s.pc = pcAt idx) (hbound : idx + 2 < 2 ^ 40)
    (h1 : (RiscvArtifact.image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd .x0 imm)))
    (h2 : (RiscvArtifact.image.code[idx + 1]?).bind decodeInstruction = some (.base (.MUL rd rd .x3)))
    (h3 : (RiscvArtifact.image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD rd .x8 rd)))
    (himm : signExtend12 imm = word slot)
    (hgp : s.getReg .x3 = word SLOT_BYTES) (hs0 : s.getReg .x8 = word s0)
    (hrd0 : rd ≠ .x0) (hrd3 : rd ≠ .x3) (hrd8 : rd ≠ .x8) :
    ∃ s', BoundedRuns regions RiscvArtifact.image s s' 3 4 ∧
      s'.pc = pcAt (idx + 3) ∧ RegUpdate s s' rd (word (slotAddr s0 slot)) := by
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc (by omega) h1
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_mul (regions := regions) hpc1 (by omega) h2
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_add (regions := regions) hpc2 (by omega) h3
  have hval : s3.getReg rd = word (slotAddr s0 slot) := by
    rw [hu3.get_eq hrd0, hu2.get_ne hrd8.symm, hu1.get_ne hrd8.symm, hs0,
        hu2.get_eq hrd0, hu1.get_eq hrd0, show s.getReg .x0 = 0 from rfl,
        show (0 : Word) + signExtend12 imm = signExtend12 imm from BitVec.zero_add _,
        himm, hu1.get_ne hrd3.symm, hgp]
    unfold word slotAddr
    rw [← BitVec.ofNat_mul, Nat.mul_comm slot SLOT_BYTES, ← BitVec.ofNat_add]
  refine ⟨s3, (r1.thenDo r2 |>.thenDo r3).mono (by omega) (by omega), hpc3, ⟨?_, fun a => by rw [hu3.2, hu2.2, hu1.2]⟩⟩
  intro r
  by_cases hr : r = rd
  · subst r; simp only [hrd0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hval]
  · simp only [hr, ↓reduceIte, false_and]
    rw [hu3.get_ne hr, hu2.get_ne hr, hu1.get_ne hr]

theorem readS20_nonneg_eq_readU20 {m : Word → Word} {addr : Nat}
    (hnn : 0 ≤ readS20 m addr) :
    (readU20 m addr : Int) = readS20 m addr ∧ readU20 m addr < HALF20 := by
  rw [readS20_eq_readU20] at hnn ⊢
  have hlt : (readU20 m addr : Int) < (MOD20 : Int) := by exact_mod_cast readU20_lt m addr
  split_ifs with h
  · exact ⟨rfl, h⟩
  · omega

theorem readS20_of_nat_lt_half {m : Word → Word} {addr : Nat} {n : Nat}
    (hu : readU20 m addr = n) (hlt : n < HALF20) :
    readS20 m addr = (n : Int) := by
  rw [readS20_eq_readU20, hu]; simp only [hlt, ↓reduceIte]

theorem readS20_pos_u_bounds {m : Word → Word} {addr : Nat}
    (hpos : 0 < readS20 m addr) :
    0 < readU20 m addr ∧ readU20 m addr < HALF20 := by
  have ⟨heq, hlt⟩ := readS20_nonneg_eq_readU20 (le_of_lt hpos)
  exact ⟨by omega, hlt⟩

-- ============================================================================
-- 10. sdiv20 (idx 714..742) — exact signed division by positive `b` (returns via s9)
-- ============================================================================

theorem sdiv20_spec {regions : MemoryRegions} {s0 dstSlot aSlot bSlot retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions)
    (hdst : dstSlot < 309) (ha : aSlot < 309) (hb : bSlot < 309)
    (hneDA : dstSlot ≠ aSlot) (hneDB : dstSlot ≠ bSlot) (hret : retIdx < 2 ^ 40)
    (hb_pos : 0 < readS20 s.getMem (slotAddr s0 bSlot))
    (ha_lo : -(HALF20 : Int) < readS20 s.getMem (slotAddr s0 aSlot))
    (hdvd : readS20 s.getMem (slotAddr s0 bSlot) ∣ readS20 s.getMem (slotAddr s0 aSlot))
    (hpc : s.pc = pcAt 714) (hs9 : s.getReg .x25 = pcAt retIdx)
    (hgp : s.getReg .x3 = word SLOT_BYTES) (hs0 : s.getReg .x8 = word s0)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 aSlot))
    (ha2 : s.getReg .x12 = word (slotAddr s0 bSlot)) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin 1080000 1080000 ∧
      fin.pc = pcAt retIdx ∧ SdivRegsPreserved s fin ∧
      MemOnlySlots s0 [dstSlot, 309, 311] s fin ∧
      readS20 fin.getMem (slotAddr s0 dstSlot) =
        readS20 s.getMem (slotAddr s0 aSlot) / readS20 s.getMem (slotAddr s0 bSlot) := by
  have hdstN : dstSlot < NUM_SLOTS := by unfold NUM_SLOTS; omega
  have haN : aSlot < NUM_SLOTS := by unfold NUM_SLOTS; omega
  have hbN : bSlot < NUM_SLOTS := by unfold NUM_SLOTS; omega
  have h309N : 309 < NUM_SLOTS := by decide
  have h311N : 311 < NUM_SLOTS := by decide
  set aVal := readS20 s.getMem (slotAddr s0 aSlot)
  set bVal := readS20 s.getMem (slotAddr s0 bSlot)
  have ⟨hb_u_pos, hb_u_half⟩ := readS20_pos_u_bounds hb_pos
  have hb_u_eq : (readU20 s.getMem (slotAddr s0 bSlot) : Int) = bVal := (readS20_nonneg_eq_readU20 (le_of_lt hb_pos)).1
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc (by decide) dec_714
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_715
  have haddrTop : s2.getReg .x11 + signExtend12 (152#12) = word (slotAddr s0 aSlot + 8 * 19) := by
    rw [hu2.get_ne (by decide), hu1.get_ne (by decide), ha1, show signExtend12 (152#12) = word 152 from rfl, word_add_nat]
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_ld hpc2 (by decide) dec_716 haddrTop
    (hv.limb_inMem haN (j := 19) (by decide)) (hv.limb_aligned _ _) (hv.perm aSlot haN 19 (by decide)).1
  obtain ⟨s4, r4, hpc4, hrg4, hme4⟩ := exec_bge (regions := regions) (tgtIdx := 735) hpc3 (by decide) dec_717 (by decide)
  have hmem4_eq : ∀ a, s4.getMem a = s.getMem a := fun a => by rw [hme4, hu3.2, hu2.2, hu1.2]
  have hregs4 : SdivRegsPreserved s s4 :=
    ((((SdivRegsPreserved.refl s).of_regUpdate hu1 rfl).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regEq hrg4
  have h24_4 : s4.getReg .x24 = word (slotAddr s0 dstSlot) := by
    rw [hrg4, hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_eq (by decide), ha0, add_sext_zero]
  have h27_4 : s4.getReg .x27 = word (slotAddr s0 bSlot) := by
    rw [hrg4, hu3.get_ne (by decide), hu2.get_eq (by decide), hu1.get_ne (by decide), ha2, add_sext_zero]
  have h11_4 : s4.getReg .x11 = word (slotAddr s0 aSlot) := by
    rw [hrg4, hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha1]
  have hx5_3 : s3.getReg .x5 = s.getMem (word (slotAddr s0 aSlot + 152)) := by
    rw [hu3.get_eq (by decide), hu2.2, hu1.2]
  have htopIff : BitVec.slt (s3.getReg .x5) (s3.getReg .x0) = true ↔ aVal < 0 := by
    rw [hx5_3, show s3.getReg .x0 = 0 from rfl]; exact topLimb_slt_zero_iff s.getMem (slotAddr s0 aSlot)
  have rpre4 := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4
  by_cases hneg : aVal < 0
  · have hslt : BitVec.slt (s3.getReg .x5) (s3.getReg .x0) = true := htopIff.mpr hneg
    simp only [hslt, ↓reduceIte] at hpc4
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_slot_addr regions 309 hpc4 (by decide) dec_718 dec_719 dec_720 (by decide)
      (hregs4.1.trans hgp) (hregs4.2.2.1.trans hs0) (by decide) (by decide) (by decide)
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_jal (regions := regions) (tgtIdx := 582) hpc5 (by decide) dec_721 (by decide)
    obtain ⟨s7, bor7, _, rneg1, hpc7, hregs7, hmem7, hnegSum7⟩ :=
      neg20_spec hv h309N haN (by decide) hpc6 (hu6.get_eq (by decide))
        (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hregs4.1, hgp])
        (by rw [hu6.get_ne (by decide), hu5.get_eq (by decide)])
        (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), h11_4])
    have hnegA_s7 : readS20 s7.getMem (slotAddr s0 309) = -aVal := by
      have hs6_a : readS20 s6.getMem (slotAddr s0 aSlot) = aVal :=
        readS20_congr (fun j _ => by rw [hu6.2, hu5.2, hmem4_eq])
      have h1 := readS20_neg_of_u hnegSum7 (by rw [hs6_a]; exact ha_lo)
      rw [hs6_a] at h1; exact h1
    have hnegA_nn : 0 ≤ readS20 s7.getMem (slotAddr s0 309) := by rw [hnegA_s7]; omega
    have ⟨hnegA_u7_eq, hnegA_u7_half⟩ := readS20_nonneg_eq_readU20 hnegA_nn
    rw [hnegA_s7] at hnegA_u7_eq
    have hregs7_all : SdivRegsPreserved s s7 :=
      ((hregs4.of_regUpdate hu5 rfl).of_regUpdate hu6 rfl).trans hregs7.toSdiv
    have hmem7_all : MemOnlySlots s0 [dstSlot, 309, 311] s s7 :=
      ((MemOnlySlots.refl s0 _ s |>.of_memEq hmem4_eq |>.of_memEq hu5.2 |>.of_memEq hu6.2).trans
        (MemOnlySlots.of_slot (by simp) hmem7))
    have h24_7 : s7.getReg .x24 = word (slotAddr s0 dstSlot) := by
      rw [hregs7.2.2.2.2.2.2.2.2.2.2.1, hu6.get_ne (by decide), hu5.get_ne (by decide), h24_4]
    have h27_7 : s7.getReg .x27 = word (slotAddr s0 bSlot) := by
      rw [hregs7.2.2.2.2.2.2.2.2.2.2.2.2.2, hu6.get_ne (by decide), hu5.get_ne (by decide), h27_4]
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_addi (regions := regions) hpc7 (by decide) dec_722
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_slot_addr regions 311 hpc8 (by decide) dec_723 dec_724 dec_725 (by decide)
      (by rw [hu8.get_ne (by decide), hregs7_all.1, hgp])
      (by rw [hu8.get_ne (by decide), hregs7_all.2.2.1, hs0]) (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hu10⟩ := exec_slot_addr regions 309 hpc9 (by decide) dec_726 dec_727 dec_728 (by decide)
      (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hregs7_all.1, hgp])
      (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hregs7_all.2.2.1, hs0]) (by decide) (by decide) (by decide)
    obtain ⟨s11, r11, hpc11, hu11⟩ := exec_addi (regions := regions) hpc10 (by decide) dec_729
    obtain ⟨s12, r12, hpc12, hu12⟩ := exec_jal (regions := regions) (tgtIdx := 646) hpc11 (by decide) dec_730 (by decide)
    have hmem12_eq : ∀ a, s12.getMem a = s7.getMem a := fun a => by rw [hu12.2, hu11.2, hu10.2, hu9.2, hu8.2]
    have hb_s12 : readU20 s12.getMem (slotAddr s0 bSlot) = readU20 s.getMem (slotAddr s0 bSlot) := by
      rw [readU20_congr (fun j _ => hmem12_eq _)]
      exact hmem7_all.readU20_other hv.inMem hbN (by simp [hdstN, h309N, h311N]) (by simp; omega)
    obtain ⟨s13, rudiv, hpc13, hregs13, hmem13, hq13, _⟩ :=
      udiv20_spec hv hdstN h311N h309N hbN (by omega) (by omega) hneDB (by decide) (by omega) (by decide)
        (by rw [hb_s12]; exact hb_u_pos) (by rw [hb_s12]; exact hb_u_half)
        hpc12 (hu12.get_eq (by decide))
        (by rw [hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
                hu9.get_ne (by decide), hu8.get_ne (by decide), hregs7_all.1, hgp])
        (by rw [hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide),
                hu9.get_ne (by decide), hu8.get_eq (by decide), h24_7, add_sext_zero])
        (by rw [hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_ne (by decide), hu9.get_eq (by decide)])
        (by rw [hu12.get_ne (by decide), hu11.get_ne (by decide), hu10.get_eq (by decide)])
        (by rw [hu12.get_ne (by decide), hu11.get_eq (by decide), hu10.get_ne (by decide),
                hu9.get_ne (by decide), hu8.get_ne (by decide), h27_7, add_sext_zero])
    have hregs13_all : SdivRegsPreserved s s13 :=
      (((((hregs7_all.of_regUpdate hu8 rfl).of_regUpdate hu9 rfl).of_regUpdate hu10 rfl).of_regUpdate hu11 rfl).of_regUpdate hu12 rfl).trans hregs13.toSdiv
    have hmem13_all : MemOnlySlots s0 [dstSlot, 309, 311] s s13 :=
      (hmem7_all.of_memEq hmem12_eq).trans (hmem13.subset (by simp))
    have h24_13 : s13.getReg .x24 = word (slotAddr s0 dstSlot) := by
      rw [hregs13.2.2.2.2.2.2.2.2.2.2.1, hu12.get_ne (by decide), hu11.get_ne (by decide),
          hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), h24_7]
    obtain ⟨s14, r14, hpc14, hu14⟩ := exec_addi (regions := regions) hpc13 (by decide) dec_731
    obtain ⟨s15, r15, hpc15, hu15⟩ := exec_addi (regions := regions) hpc14 (by decide) dec_732
    obtain ⟨s16, r16, hpc16, hu16⟩ := exec_jal (regions := regions) (tgtIdx := 582) hpc15 (by decide) dec_733 (by decide)
    obtain ⟨s17, bor17, _, rneg2, hpc17, hregs17, hmem17, hnegSum17⟩ :=
      neg20_spec hv hdstN hdstN (by decide) hpc16 (hu16.get_eq (by decide))
        (by rw [hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_ne (by decide), hregs13_all.1, hgp])
        (by rw [hu16.get_ne (by decide), hu15.get_ne (by decide), hu14.get_eq (by decide), h24_13, add_sext_zero])
        (by rw [hu16.get_ne (by decide), hu15.get_eq (by decide), hu14.get_ne (by decide), h24_13, add_sext_zero])
    have hregs17_all : SdivRegsPreserved s s17 :=
      (((hregs13_all.of_regUpdate hu14 rfl).of_regUpdate hu15 rfl).of_regUpdate hu16 rfl).trans hregs17.toSdiv
    obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpc17 (by decide) hret dec_734
      (hregs17_all.2.2.2.2.2.2.2.2.2.2.1.trans hs9)
    have hq13_val : readS20 s13.getMem (slotAddr s0 dstSlot) = -(aVal / bVal) := by
      have hq_nat : readU20 s13.getMem (slotAddr s0 dstSlot) =
          readU20 s7.getMem (slotAddr s0 309) / readU20 s.getMem (slotAddr s0 bSlot) := by
        rw [hq13, readU20_congr (fun j _ => hmem12_eq _), hb_s12]
      have hq_lt : readU20 s7.getMem (slotAddr s0 309) / readU20 s.getMem (slotAddr s0 bSlot) < HALF20 :=
        (Nat.div_le_self _ _).trans_lt hnegA_u7_half
      rw [readS20_of_nat_lt_half hq_nat hq_lt]
      obtain ⟨q, hq⟩ := hdvd
      have hq_neg : q < 0 := by
        by_contra hge
        have : 0 ≤ bVal * q := mul_nonneg (le_of_lt hb_pos) (by omega)
        omega
      have hdiv_exact : aVal / bVal = q := by
        rw [hq, Int.mul_ediv_cancel_left q (by omega)]
      have hnat_div : ((readU20 s7.getMem (slotAddr s0 309) / readU20 s.getMem (slotAddr s0 bSlot) : Nat) : Int) = -q := by
        have hmul : (readU20 s7.getMem (slotAddr s0 309) : Int) = (readU20 s.getMem (slotAddr s0 bSlot) : Int) * (-q) := by
          rw [hnegA_u7_eq, hb_u_eq, hq]; ring
        have hnat_mul : readU20 s7.getMem (slotAddr s0 309) = readU20 s.getMem (slotAddr s0 bSlot) * (-q).toNat := by
          have hqnn : ((-q).toNat : Int) = -q := Int.toNat_of_nonneg (by omega)
          rw [← hqnn] at hmul; exact_mod_cast hmul
        rw [hnat_mul, Nat.mul_div_cancel_left _ hb_u_pos]
        exact Int.toNat_of_nonneg (by omega)
      rw [hdiv_exact, hnat_div]
    have hfin_val : readS20 fin.getMem (slotAddr s0 dstSlot) = aVal / bVal := by
      rw [readS20_congr (fun j _ => hmeF _)]
      have hs16 : readS20 s16.getMem (slotAddr s0 dstSlot) = -(aVal / bVal) := by
        rw [readS20_congr (fun j _ => by rw [hu16.2, hu15.2, hu14.2])]; exact hq13_val
      have hlo16 : -(HALF20 : Int) < readS20 s16.getMem (slotAddr s0 dstSlot) := by
        rw [hs16]
        obtain ⟨q, hq⟩ := hdvd
        have hdiv : aVal / bVal = q := by rw [hq, Int.mul_ediv_cancel_left q (by omega)]
        rw [hdiv]
        have hq_neg : q < 0 := by
          by_contra hge
          have : 0 ≤ bVal * q := mul_nonneg (le_of_lt hb_pos) (by omega)
          omega
        have hH : (0 : Int) < (HALF20 : Int) := HALF20_pos
        omega
      rw [readS20_neg_of_u hnegSum17 hlo16, hs16, neg_neg]
    have hmemF_all : MemOnlySlots s0 [dstSlot, 309, 311] s fin :=
      (((hmem13_all.of_memEq hu14.2 |>.of_memEq hu15.2 |>.of_memEq hu16.2).trans
        (MemOnlySlots.of_slot (by simp) hmem17)).of_memEq hmeF)
    have rfull := rpre4.thenDo r5 |>.thenDo r6 |>.thenDo rneg1 |>.thenDo r8 |>.thenDo r9
      |>.thenDo r10 |>.thenDo r11 |>.thenDo r12 |>.thenDo rudiv |>.thenDo r14 |>.thenDo r15
      |>.thenDo r16 |>.thenDo rneg2 |>.thenDo rret
    exact ⟨fin, rfull.mono (by norm_num) (by norm_num), hpcF, hregs17_all.of_regEq hrgF, hmemF_all, hfin_val⟩
  · have hnn : 0 ≤ aVal := by omega
    have hslt : BitVec.slt (s3.getReg .x5) (s3.getReg .x0) = false := by
      rw [Bool.eq_false_iff, ne_eq, htopIff]; exact hneg
    simp only [hslt, ↓reduceIte] at hpc4
    obtain ⟨s5, r5, hpc5, hu5⟩ := exec_addi (regions := regions) hpc4 (by decide) dec_735
    obtain ⟨s6, r6, hpc6, hu6⟩ := exec_addi (regions := regions) hpc5 (by decide) dec_736
    obtain ⟨s7, r7, hpc7, hu7⟩ := exec_slot_addr regions 311 hpc6 (by decide) dec_737 dec_738 dec_739 (by decide)
      (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hregs4.1, hgp])
      (by rw [hu6.get_ne (by decide), hu5.get_ne (by decide), hregs4.2.2.1, hs0]) (by decide) (by decide) (by decide)
    obtain ⟨s8, r8, hpc8, hu8⟩ := exec_addi (regions := regions) hpc7 (by decide) dec_740
    obtain ⟨s9, r9, hpc9, hu9⟩ := exec_jal (regions := regions) (tgtIdx := 646) hpc8 (by decide) dec_741 (by decide)
    have hmem9_eq : ∀ a, s9.getMem a = s.getMem a := fun a => by rw [hu9.2, hu8.2, hu7.2, hu6.2, hu5.2, hmem4_eq]
    obtain ⟨s10, rudiv, hpc10, hregs10, hmem10, hq10, _⟩ :=
      udiv20_spec hv hdstN h311N haN hbN (by omega) hneDA hneDB (by omega) (by omega) (by decide)
        (by rw [readU20_congr (fun j _ => hmem9_eq _)]; exact hb_u_pos)
        (by rw [readU20_congr (fun j _ => hmem9_eq _)]; exact hb_u_half)
        hpc9 (hu9.get_eq (by decide))
        (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
                hu6.get_ne (by decide), hu5.get_ne (by decide), hregs4.1, hgp])
        (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
                hu6.get_eq (by decide), hu5.get_ne (by decide), h24_4, add_sext_zero])
        (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_eq (by decide)])
        (by rw [hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide),
                hu6.get_ne (by decide), hu5.get_eq (by decide), h11_4, add_sext_zero])
        (by rw [hu9.get_ne (by decide), hu8.get_eq (by decide), hu7.get_ne (by decide),
                hu6.get_ne (by decide), hu5.get_ne (by decide), h27_4, add_sext_zero])
    have hregs10_all : SdivRegsPreserved s s10 :=
      (((((hregs4.of_regUpdate hu5 rfl).of_regUpdate hu6 rfl).of_regUpdate hu7 rfl).of_regUpdate hu8 rfl).of_regUpdate hu9 rfl).trans hregs10.toSdiv
    obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpc10 (by decide) hret dec_742
      (hregs10_all.2.2.2.2.2.2.2.2.2.2.1.trans hs9)
    have ⟨ha_u_eq, ha_u_half⟩ := readS20_nonneg_eq_readU20 hnn
    have hfin_val : readS20 fin.getMem (slotAddr s0 dstSlot) = aVal / bVal := by
      rw [readS20_congr (fun j _ => hmeF _)]
      have hq_nat : readU20 s10.getMem (slotAddr s0 dstSlot) =
          readU20 s.getMem (slotAddr s0 aSlot) / readU20 s.getMem (slotAddr s0 bSlot) := by
        rw [hq10, readU20_congr (fun j _ => hmem9_eq _), readU20_congr (fun j _ => hmem9_eq _)]
      have hq_lt : readU20 s.getMem (slotAddr s0 aSlot) / readU20 s.getMem (slotAddr s0 bSlot) < HALF20 :=
        (Nat.div_le_self _ _).trans_lt ha_u_half
      rw [readS20_of_nat_lt_half hq_nat hq_lt]
      dsimp only [aVal, bVal] at ha_u_eq hb_u_eq ⊢
      rw [← ha_u_eq, ← hb_u_eq]
      exact (Int.natCast_ediv _ _).symm
    have hmemF_all : MemOnlySlots s0 [dstSlot, 309, 311] s fin :=
      (((MemOnlySlots.refl s0 _ s |>.of_memEq hmem9_eq).trans (hmem10.subset (by simp))).of_memEq hmeF)
    have rfull := rpre4.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo rudiv |>.thenDo rret
    exact ⟨fin, rfull.mono (by norm_num) (by norm_num), hpcF, hregs10_all.of_regEq hrgF, hmemF_all, hfin_val⟩

-- ============================================================================
-- 11. rdiv20 (idx 743..824) — floor((2*a + b) / (2*b)) for b > 0 (returns via s9)
-- ============================================================================

private theorem rdiv_or_loop {regions : MemoryRegions} {s0 : Nat}
    (hv : ScratchValid s0 regions) (s_orig : State) :
    ∀ k, 0 < k → k ≤ LIMBS → ∀ (s : State) (acc : Word),
      s.pc = pcAt 792 →
      s.getReg .x3 = word SLOT_BYTES →
      s.getReg .x11 = word (slotAddr s0 311) →
      s.getReg .x5 = word (8 * (LIMBS - k)) →
      s.getReg .x7 = acc →
      (acc = 0 ↔ readUN (LIMBS - k) s_orig.getMem (slotAddr s0 311) = 0) →
      LeafRegsPreserved s_orig s →
      (∀ a, s.getMem a = s_orig.getMem a) →
      ∃ fin, BoundedRuns regions RiscvArtifact.image s fin (5 * k) (5 * k) ∧
        fin.pc = pcAt 797 ∧
        (fin.getReg .x7 = 0 ↔ readU20 s_orig.getMem (slotAddr s0 311) = 0) ∧
        LeafRegsPreserved s_orig fin ∧ (∀ a, fin.getMem a = s_orig.getMem a) := by
  have hL : LIMBS = 20 := rfl
  have hSB : SLOT_BYTES = 160 := rfl
  have h311N : 311 < NUM_SLOTS := by decide
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hk s acc hpc hgp ha1 hx5 hx7 hacc hregs hmem
    set idx := LIMBS - (m + 1)
    have hidx : idx < LIMBS := by omega
    obtain ⟨s1, r1, hpc1, hu1⟩ := exec_add (regions := regions) hpc (by decide) dec_792
    have hA : s1.getReg .x28 + signExtend12 (0#12) = word (slotAddr s0 311 + 8 * idx) := by
      rw [add_sext_zero, hu1.get_eq (by decide), ha1, hx5, word_add_nat]
    obtain ⟨s2, r2, hpc2, hu2⟩ := exec_ld hpc1 (by decide) dec_793 hA
      (hv.limb_inMem h311N hidx) (hv.limb_aligned _ _) (hv.perm 311 h311N idx hidx).1
    obtain ⟨s3, r3, hpc3, hu3⟩ := exec_or (regions := regions) hpc2 (by decide) dec_794
    obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_795
    obtain ⟨s5, r5, hpc5, hrg5, hme5⟩ := exec_bne (regions := regions) (tgtIdx := 792) hpc4 (by decide) dec_796 (by decide)
    have rstep := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5
    set w := s_orig.getMem (word (slotAddr s0 311 + 8 * idx))
    have h7_3 : s3.getReg .x7 = acc ||| w := by
      rw [hu3.get_eq (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx7,
          hu2.get_eq (by decide), hu1.2, hmem]
    have h7_5 : s5.getReg .x7 = acc ||| w := by rw [hrg5, hu4.get_ne (by decide), h7_3]
    have hor0 : acc ||| w = 0 ↔ acc = 0 ∧ w = 0 := by
      constructor
      · intro h
        have h1 : ∀ i, (acc ||| w).getLsbD i = false := fun i => by rw [h]; simp
        constructor
        · apply BitVec.eq_of_getLsbD_eq; intro i
          have := h1 i; rw [BitVec.getLsbD_or] at this; simp_all
        · apply BitVec.eq_of_getLsbD_eq; intro i
          have := h1 i; rw [BitVec.getLsbD_or] at this; simp_all
      · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
    have hacc_next : acc ||| w = 0 ↔ readUN (idx + 1) s_orig.getMem (slotAddr s0 311) = 0 := by
      rw [hor0, hacc, readUN_succ, Nat.add_eq_zero_iff]
      have hpow : 0 < 2 ^ (64 * idx) := by positivity
      have hw0 : w = 0 ↔ w.toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
      rw [hw0, Nat.mul_eq_zero]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨h1, h2⟩
        · omega
    have hx5_4 : s4.getReg .x5 = word (8 * (idx + 1)) := by
      rw [hu4.get_eq (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hx5, add_sext_8]
    have hgp4 : s4.getReg .x3 = word SLOT_BYTES := by
      rw [hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), hgp]
    have hregs5 := ((((hregs.of_regUpdate hu1 rfl).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl).of_regEq hrg5
    have hmem5 : ∀ a, s5.getMem a = s_orig.getMem a := fun a => by rw [hme5, hu4.2, hu3.2, hu2.2, hu1.2, hmem]
    cases m with
    | zero =>
      have heq : s4.getReg .x5 = s4.getReg .x3 := by rw [hx5_4, hgp4]; exact congrArg word (by omega)
      rw [ite_eq_right (fun h => absurd heq h)] at hpc5
      have hidx20 : idx + 1 = LIMBS := by omega
      rw [hidx20] at hacc_next
      exact ⟨s5, rstep.mono (by omega) (by omega), hpc5, by rw [h7_5]; exact hacc_next, hregs5, hmem5⟩
    | succ m' =>
      have hne : s4.getReg .x5 ≠ s4.getReg .x3 := by rw [hx5_4, hgp4]; exact word_8_ne_slotBytes (by omega)
      rw [ite_eq_left (fun h => absurd h hne)] at hpc5
      have hidx_eq : idx + 1 = LIMBS - (m' + 1) := by omega
      rw [hidx_eq] at hacc_next
      obtain ⟨fin, rrest, hpcF, h7F, hregsF, hmemF⟩ :=
        ih (by omega) (by omega) s5 (acc ||| w) hpc5 (by rw [hrg5, hgp4])
          (by rw [hrg5, hu4.get_ne (by decide), hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_ne (by decide), ha1])
          (by rw [hrg5, hx5_4]; exact congrArg word (by omega)) h7_5 hacc_next hregs5 hmem5
      exact ⟨fin, (rstep.thenDo rrest).mono (by omega) (by omega), hpcF, h7F, hregsF, hmemF⟩

private theorem rdiv20_setup {regions : MemoryRegions} {s0 dstSlot aSlot bSlot retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions)
    (hdst : dstSlot < 309) (ha : aSlot < 309) (hb : bSlot < 309)
    (hb_pos : 0 < readS20 s.getMem (slotAddr s0 bSlot))
    (h2a_lo : -(HALF20 : Int) ≤ 2 * readS20 s.getMem (slotAddr s0 aSlot))
    (h2a_hi : 2 * readS20 s.getMem (slotAddr s0 aSlot) < (HALF20 : Int))
    (hnum_lo : -(HALF20 : Int) < 2 * readS20 s.getMem (slotAddr s0 aSlot) + readS20 s.getMem (slotAddr s0 bSlot))
    (hnum_hi : 2 * readS20 s.getMem (slotAddr s0 aSlot) + readS20 s.getMem (slotAddr s0 bSlot) < (HALF20 : Int))
    (h2b_hi : 2 * readS20 s.getMem (slotAddr s0 bSlot) < (HALF20 : Int))
    (hpc : s.pc = pcAt 743) (hs9 : s.getReg .x25 = pcAt retIdx)
    (hgp : s.getReg .x3 = word SLOT_BYTES) (hs0 : s.getReg .x8 = word s0)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 aSlot))
    (ha2 : s.getReg .x12 = word (slotAddr s0 bSlot)) :
    ∃ s19, BoundedRuns regions RiscvArtifact.image s s19 900 900 ∧
      s19.pc = (if 2 * readS20 s.getMem (slotAddr s0 aSlot) + readS20 s.getMem (slotAddr s0 bSlot) < 0
                then pcAt 769 else pcAt 813) ∧
      SdivRegsPreserved s s19 ∧
      s19.getReg .x24 = word (slotAddr s0 dstSlot) ∧
      MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s s19 ∧
      readS20 s19.getMem (slotAddr s0 309) =
        2 * readS20 s.getMem (slotAddr s0 aSlot) + readS20 s.getMem (slotAddr s0 bSlot) ∧
      readS20 s19.getMem (slotAddr s0 310) = 2 * readS20 s.getMem (slotAddr s0 bSlot) := by
  have haN : aSlot < NUM_SLOTS := by unfold NUM_SLOTS; omega
  have hbN : bSlot < NUM_SLOTS := by unfold NUM_SLOTS; omega
  have h309N : 309 < NUM_SLOTS := by decide
  have h310N : 310 < NUM_SLOTS := by decide
  set aVal := readS20 s.getMem (slotAddr s0 aSlot)
  set bVal := readS20 s.getMem (slotAddr s0 bSlot)
  set num := 2 * aVal + bVal
  set den := 2 * bVal
  have hHpos : (0 : Int) < (HALF20 : Int) := HALF20_pos
  obtain ⟨s1, r1, hpc1, hu1⟩ := exec_addi (regions := regions) hpc (by decide) dec_743
  obtain ⟨s2, r2, hpc2, hu2⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_744
  obtain ⟨s3, r3, hpc3, hu3⟩ := exec_slot_addr regions 309 hpc2 (by decide) dec_745 dec_746 dec_747 (by decide)
    (by rw [hu2.get_ne (by decide), hu1.get_ne (by decide), hgp])
    (by rw [hu2.get_ne (by decide), hu1.get_ne (by decide), hs0]) (by decide) (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hu4⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_748
  obtain ⟨s5, r5, hpc5, hu5⟩ := exec_jal (regions := regions) (tgtIdx := 550) hpc4 (by decide) dec_749 (by decide)
  have hmem5_eq : ∀ a, s5.getMem a = s.getMem a := fun a => by rw [hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]
  obtain ⟨s6, c6, _, radd1, hpc6, hregs6, hmem6, hsum6⟩ :=
    add20_spec hv h309N haN haN (by decide) hpc5 (hu5.get_eq (by decide))
      (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
              hu2.get_ne (by decide), hu1.get_ne (by decide), hgp])
      (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_eq (by decide)])
      (by rw [hu5.get_ne (by decide), hu4.get_ne (by decide), hu3.get_ne (by decide),
              hu2.get_ne (by decide), hu1.get_ne (by decide), ha1])
      (by rw [hu5.get_ne (by decide), hu4.get_eq (by decide), hu3.get_ne (by decide),
              hu2.get_ne (by decide), hu1.get_ne (by decide), ha1, add_sext_zero])
  have hT8_6 : readS20 s6.getMem (slotAddr s0 309) = 2 * aVal := by
    have hs5a : readS20 s5.getMem (slotAddr s0 aSlot) = aVal := readS20_congr (fun j _ => hmem5_eq _)
    have h1 := readS20_add_of_u hsum6 (by rw [hs5a]; omega) (by rw [hs5a]; omega)
    rw [hs5a] at h1; omega
  have hregs6_all : SdivRegsPreserved s s6 :=
    (((((SdivRegsPreserved.refl s).of_regUpdate hu1 rfl).of_regUpdate hu2 rfl).of_regUpdate hu3 rfl).of_regUpdate hu4 rfl |>.of_regUpdate hu5 rfl).trans hregs6.toSdiv
  have hmem6_all : MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s s6 :=
    (MemOnlySlots.refl s0 _ s |>.of_memEq hmem5_eq).trans (MemOnlySlots.of_slot (by simp) hmem6)
  have h24_6 : s6.getReg .x24 = word (slotAddr s0 dstSlot) := by
    rw [hregs6.2.2.2.2.2.2.2.2.2.2.1, hu5.get_ne (by decide), hu4.get_ne (by decide),
        hu3.get_ne (by decide), hu2.get_ne (by decide), hu1.get_eq (by decide), ha0, add_sext_zero]
  have h27_6 : s6.getReg .x27 = word (slotAddr s0 bSlot) := by
    rw [hregs6.2.2.2.2.2.2.2.2.2.2.2.2.2, hu5.get_ne (by decide), hu4.get_ne (by decide),
        hu3.get_ne (by decide), hu2.get_eq (by decide), hu1.get_ne (by decide), ha2, add_sext_zero]
  obtain ⟨s7, r7, hpc7, hu7⟩ := exec_slot_addr regions 309 hpc6 (by decide) dec_750 dec_751 dec_752 (by decide)
    (hregs6_all.1.trans hgp) (hregs6_all.2.2.1.trans hs0) (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hu8⟩ := exec_slot_addr regions 309 hpc7 (by decide) dec_753 dec_754 dec_755 (by decide)
    (by rw [hu7.get_ne (by decide), hregs6_all.1, hgp])
    (by rw [hu7.get_ne (by decide), hregs6_all.2.2.1, hs0]) (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hu9⟩ := exec_addi (regions := regions) hpc8 (by decide) dec_756
  obtain ⟨s10, r10, hpc10, hu10⟩ := exec_jal (regions := regions) (tgtIdx := 550) hpc9 (by decide) dec_757 (by decide)
  have hmem10_eq : ∀ a, s10.getMem a = s6.getMem a := fun a => by rw [hu10.2, hu9.2, hu8.2, hu7.2]
  have hb_10 : readS20 s10.getMem (slotAddr s0 bSlot) = bVal := by
    rw [readS20_congr (fun j _ => hmem10_eq _), hmem6.readS20_other hv.inMem h309N hbN (by omega),
        readS20_congr (fun j _ => hmem5_eq _)]
  have hT8_10 : readS20 s10.getMem (slotAddr s0 309) = 2 * aVal := by
    rw [readS20_congr (fun j _ => hmem10_eq _)]; exact hT8_6
  obtain ⟨s11, c11, _, radd2, hpc11, hregs11, hmem11, hsum11⟩ :=
    add20_spec hv h309N h309N hbN (by decide) hpc10 (hu10.get_eq (by decide))
      (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), hregs6_all.1, hgp])
      (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_ne (by decide), hu7.get_eq (by decide)])
      (by rw [hu10.get_ne (by decide), hu9.get_ne (by decide), hu8.get_eq (by decide)])
      (by rw [hu10.get_ne (by decide), hu9.get_eq (by decide), hu8.get_ne (by decide), hu7.get_ne (by decide), h27_6, add_sext_zero])
  have hT8_11 : readS20 s11.getMem (slotAddr s0 309) = num := by
    have h1 := readS20_add_of_u hsum11 (by rw [hT8_10, hb_10]; omega) (by rw [hT8_10, hb_10]; omega)
    rw [hT8_10, hb_10] at h1; exact h1
  have hregs11_all : SdivRegsPreserved s s11 :=
    ((((hregs6_all.of_regUpdate hu7 rfl).of_regUpdate hu8 rfl).of_regUpdate hu9 rfl).of_regUpdate hu10 rfl).trans hregs11.toSdiv
  have hmem11_all : MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s s11 :=
    (hmem6_all.of_memEq hmem10_eq).trans (MemOnlySlots.of_slot (by simp) hmem11)
  have h24_11 : s11.getReg .x24 = word (slotAddr s0 dstSlot) := by
    rw [hregs11.2.2.2.2.2.2.2.2.2.2.1, hu10.get_ne (by decide), hu9.get_ne (by decide),
        hu8.get_ne (by decide), hu7.get_ne (by decide), h24_6]
  have h27_11 : s11.getReg .x27 = word (slotAddr s0 bSlot) := by
    rw [hregs11.2.2.2.2.2.2.2.2.2.2.2.2.2, hu10.get_ne (by decide), hu9.get_ne (by decide),
        hu8.get_ne (by decide), hu7.get_ne (by decide), h27_6]
  obtain ⟨s12, r12, hpc12, hu12⟩ := exec_slot_addr regions 310 hpc11 (by decide) dec_758 dec_759 dec_760 (by decide)
    (hregs11_all.1.trans hgp) (hregs11_all.2.2.1.trans hs0) (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hu13⟩ := exec_addi (regions := regions) hpc12 (by decide) dec_761
  obtain ⟨s14, r14, hpc14, hu14⟩ := exec_addi (regions := regions) hpc13 (by decide) dec_762
  obtain ⟨s15, r15, hpc15, hu15⟩ := exec_jal (regions := regions) (tgtIdx := 550) hpc14 (by decide) dec_763 (by decide)
  have hmem15_eq : ∀ a, s15.getMem a = s11.getMem a := fun a => by rw [hu15.2, hu14.2, hu13.2, hu12.2]
  have hb_15 : readS20 s15.getMem (slotAddr s0 bSlot) = bVal := by
    rw [readS20_congr (fun j _ => hmem15_eq _), hmem11.readS20_other hv.inMem h309N hbN (by omega), hb_10]
  obtain ⟨s16, c16, _, radd3, hpc16, hregs16, hmem16, hsum16⟩ :=
    add20_spec hv h310N hbN hbN (by decide) hpc15 (hu15.get_eq (by decide))
      (by rw [hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_ne (by decide), hu12.get_ne (by decide), hregs11_all.1, hgp])
      (by rw [hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_ne (by decide), hu12.get_eq (by decide)])
      (by rw [hu15.get_ne (by decide), hu14.get_ne (by decide), hu13.get_eq (by decide), hu12.get_ne (by decide), h27_11, add_sext_zero])
      (by rw [hu15.get_ne (by decide), hu14.get_eq (by decide), hu13.get_ne (by decide), hu12.get_ne (by decide), h27_11, add_sext_zero])
  have hT9_16 : readS20 s16.getMem (slotAddr s0 310) = den := by
    have h1 := readS20_add_of_u hsum16 (by rw [hb_15]; omega) (by rw [hb_15]; omega)
    rw [hb_15] at h1; omega
  have hT8_16 : readS20 s16.getMem (slotAddr s0 309) = num := by
    rw [hmem16.readS20_other hv.inMem h310N h309N (by decide), readS20_congr (fun j _ => hmem15_eq _), hT8_11]
  have hregs16_all : SdivRegsPreserved s s16 :=
    ((((hregs11_all.of_regUpdate hu12 rfl).of_regUpdate hu13 rfl).of_regUpdate hu14 rfl).of_regUpdate hu15 rfl).trans hregs16.toSdiv
  have hmem16_all : MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s s16 :=
    (hmem11_all.of_memEq hmem15_eq).trans (MemOnlySlots.of_slot (by simp) hmem16)
  have h24_16 : s16.getReg .x24 = word (slotAddr s0 dstSlot) := by
    rw [hregs16.2.2.2.2.2.2.2.2.2.2.1, hu15.get_ne (by decide), hu14.get_ne (by decide),
        hu13.get_ne (by decide), hu12.get_ne (by decide), h24_11]
  obtain ⟨s17, r17, hpc17, hu17⟩ := exec_slot_addr regions 309 hpc16 (by decide) dec_764 dec_765 dec_766 (by decide)
    (hregs16_all.1.trans hgp) (hregs16_all.2.2.1.trans hs0) (by decide) (by decide) (by decide)
  have htopA : s17.getReg .x6 + signExtend12 (152#12) = word (slotAddr s0 309 + 8 * 19) := by
    rw [hu17.get_eq (by decide), show signExtend12 (152#12) = word 152 from rfl, word_add_nat]
  obtain ⟨s18, r18, hpc18, hu18⟩ := exec_ld hpc17 (by decide) dec_767 htopA
    (hv.limb_inMem h309N (j := 19) (by decide)) (hv.limb_aligned _ _) (hv.perm 309 h309N 19 (by decide)).1
  obtain ⟨s19, r19, hpc19, hrg19, hme19⟩ := exec_bge (regions := regions) (tgtIdx := 813) hpc18 (by decide) dec_768 (by decide)
  have hmem19_eq : ∀ a, s19.getMem a = s16.getMem a := fun a => by rw [hme19, hu18.2, hu17.2]
  have htopIff : BitVec.slt (s18.getReg .x5) (s18.getReg .x0) = true ↔ num < 0 := by
    rw [hu18.get_eq (by decide), hu17.2, show s18.getReg .x0 = 0 from rfl, ← hT8_16]
    exact topLimb_slt_zero_iff s16.getMem (slotAddr s0 309)
  have hpc19' : s19.pc = if num < 0 then pcAt 769 else pcAt 813 := by
    rw [hpc19]
    by_cases hneg : num < 0
    · have h1 := htopIff.mpr hneg; simp only [h1, hneg, ↓reduceIte]; rfl
    · have h1 : BitVec.slt (s18.getReg .x5) (s18.getReg .x0) = false := by
        rw [Bool.eq_false_iff, ne_eq, htopIff]; exact hneg
      simp only [h1, hneg, ↓reduceIte]
  have rpre19 : BoundedRuns regions RiscvArtifact.image s s19 900 900 :=
    (r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo radd1
      |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo radd2
      |>.thenDo r12 |>.thenDo r13 |>.thenDo r14 |>.thenDo r15 |>.thenDo radd3
      |>.thenDo r17 |>.thenDo r18 |>.thenDo r19).mono (by norm_num) (by norm_num)
  exact ⟨s19, rpre19, hpc19',
    ((hregs16_all.of_regUpdate hu17 rfl).of_regUpdate hu18 rfl).of_regEq hrg19,
    by rw [hrg19, hu18.get_ne (by decide), hu17.get_ne (by decide), h24_16],
    hmem16_all.of_memEq hmem19_eq,
    by rw [readS20_congr (fun j _ => hmem19_eq _)]; exact hT8_16,
    by rw [readS20_congr (fun j _ => hmem19_eq _)]; exact hT9_16⟩

private theorem rdiv20_neg_branch {regions : MemoryRegions} {s0 dstSlot retIdx : Nat} {s19 : State}
    {num den : Int}
    (hv : ScratchValid s0 regions) (hdst : dstSlot < 309) (hret : retIdx < 2 ^ 40)
    (hnum_neg : num < 0) (hnum_lo : -(HALF20 : Int) < num)
    (hden_ge2 : 2 ≤ den) (hden_hi : den < (HALF20 : Int))
    (hT8 : readS20 s19.getMem (slotAddr s0 309) = num)
    (hT9 : readS20 s19.getMem (slotAddr s0 310) = den)
    (hpc : s19.pc = pcAt 769) (hs9 : s19.getReg .x25 = pcAt retIdx)
    (hgp : s19.getReg .x3 = word SLOT_BYTES) (hs0 : s19.getReg .x8 = word s0)
    (h24 : s19.getReg .x24 = word (slotAddr s0 dstSlot)) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s19 fin 1082000 1082000 ∧
      fin.pc = pcAt retIdx ∧ SdivRegsPreserved s19 fin ∧
      MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s19 fin ∧
      readS20 fin.getMem (slotAddr s0 dstSlot) = num / den := by
  have hdstN : dstSlot < NUM_SLOTS := by unfold NUM_SLOTS; omega
  have h309N : 309 < NUM_SLOTS := by decide
  have h310N : 310 < NUM_SLOTS := by decide
  have h311N : 311 < NUM_SLOTS := by decide
  have h312N : 312 < NUM_SLOTS := by decide
  have hHpos : (0 : Int) < (HALF20 : Int) := HALF20_pos
  have hT9_pos19 : 0 < readS20 s19.getMem (slotAddr s0 310) := by rw [hT9]; omega
  have ⟨hT9_u_pos, hT9_u_half⟩ := readS20_pos_u_bounds hT9_pos19
  have hT9_u_eq : (readU20 s19.getMem (slotAddr s0 310) : Int) = den := by
    rw [← hT9]; exact (readS20_nonneg_eq_readU20 (le_of_lt hT9_pos19)).1
  -- 769..775: T8 = -T8
  obtain ⟨s20, r20, hpc20, hu20⟩ := exec_slot_addr regions 309 hpc (by decide) dec_769 dec_770 dec_771 (by decide)
    hgp hs0 (by decide) (by decide) (by decide)
  obtain ⟨s21, r21, hpc21, hu21⟩ := exec_slot_addr regions 309 hpc20 (by decide) dec_772 dec_773 dec_774 (by decide)
    (by rw [hu20.get_ne (by decide), hgp]) (by rw [hu20.get_ne (by decide), hs0]) (by decide) (by decide) (by decide)
  obtain ⟨s22, r22, hpc22, hu22⟩ := exec_jal (regions := regions) (tgtIdx := 582) hpc21 (by decide) dec_775 (by decide)
  have hmem22_eq : ∀ a, s22.getMem a = s19.getMem a := fun a => by rw [hu22.2, hu21.2, hu20.2]
  obtain ⟨s23, bor23, _, rneg1, hpc23, hregs23, hmem23, hnegSum23⟩ :=
    neg20_spec hv h309N h309N (by decide) hpc22 (hu22.get_eq (by decide))
      (by rw [hu22.get_ne (by decide), hu21.get_ne (by decide), hu20.get_ne (by decide), hgp])
      (by rw [hu22.get_ne (by decide), hu21.get_ne (by decide), hu20.get_eq (by decide)])
      (by rw [hu22.get_ne (by decide), hu21.get_eq (by decide)])
  have hT8_23 : readS20 s23.getMem (slotAddr s0 309) = -num := by
    have hs22 : readS20 s22.getMem (slotAddr s0 309) = num := by rw [readS20_congr (fun j _ => hmem22_eq _), hT8]
    have h1 := readS20_neg_of_u hnegSum23 (by rw [hs22]; exact hnum_lo)
    rw [hs22] at h1; exact h1
  have hT8_nn23 : 0 ≤ readS20 s23.getMem (slotAddr s0 309) := by rw [hT8_23]; omega
  have ⟨hT8_u23_eq, hT8_u23_half⟩ := readS20_nonneg_eq_readU20 hT8_nn23
  rw [hT8_23] at hT8_u23_eq
  have hT9_23 : readU20 s23.getMem (slotAddr s0 310) = readU20 s19.getMem (slotAddr s0 310) := by
    rw [hmem23.readU20_other hv.inMem h309N h310N (by decide), readU20_congr (fun j _ => hmem22_eq _)]
  have hregs23_all : SdivRegsPreserved s19 s23 :=
    ((((SdivRegsPreserved.refl s19).of_regUpdate hu20 rfl).of_regUpdate hu21 rfl).of_regUpdate hu22 rfl).trans hregs23.toSdiv
  have hmem23_all : MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s19 s23 :=
    (MemOnlySlots.refl s0 _ s19 |>.of_memEq hmem22_eq).trans (MemOnlySlots.of_slot (by simp) hmem23)
  have h24_23 : s23.getReg .x24 = word (slotAddr s0 dstSlot) := by
    rw [hregs23.2.2.2.2.2.2.2.2.2.2.1, hu22.get_ne (by decide), hu21.get_ne (by decide), hu20.get_ne (by decide), h24]
  -- 776..786: udiv20(dst, T10, T8, T9)
  obtain ⟨s24, r24, hpc24, hu24⟩ := exec_addi (regions := regions) hpc23 (by decide) dec_776
  obtain ⟨s25, r25, hpc25, hu25⟩ := exec_slot_addr regions 311 hpc24 (by decide) dec_777 dec_778 dec_779 (by decide)
    (by rw [hu24.get_ne (by decide), hregs23_all.1, hgp])
    (by rw [hu24.get_ne (by decide), hregs23_all.2.2.1, hs0]) (by decide) (by decide) (by decide)
  obtain ⟨s26, r26, hpc26, hu26⟩ := exec_slot_addr regions 309 hpc25 (by decide) dec_780 dec_781 dec_782 (by decide)
    (by rw [hu25.get_ne (by decide), hu24.get_ne (by decide), hregs23_all.1, hgp])
    (by rw [hu25.get_ne (by decide), hu24.get_ne (by decide), hregs23_all.2.2.1, hs0]) (by decide) (by decide) (by decide)
  obtain ⟨s27, r27, hpc27, hu27⟩ := exec_slot_addr regions 310 hpc26 (by decide) dec_783 dec_784 dec_785 (by decide)
    (by rw [hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_ne (by decide), hregs23_all.1, hgp])
    (by rw [hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_ne (by decide), hregs23_all.2.2.1, hs0])
    (by decide) (by decide) (by decide)
  obtain ⟨s28, r28, hpc28, hu28⟩ := exec_jal (regions := regions) (tgtIdx := 646) hpc27 (by decide) dec_786 (by decide)
  have hmem28_eq : ∀ a, s28.getMem a = s23.getMem a := fun a => by rw [hu28.2, hu27.2, hu26.2, hu25.2, hu24.2]
  obtain ⟨s29, rudiv, hpc29, hregs29, hmem29, hq29, hr29⟩ :=
    udiv20_spec hv hdstN h311N h309N h310N (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (by rw [readU20_congr (fun j _ => hmem28_eq _), hT9_23]; exact hT9_u_pos)
      (by rw [readU20_congr (fun j _ => hmem28_eq _), hT9_23]; exact hT9_u_half)
      hpc28 (hu28.get_eq (by decide))
      (by rw [hu28.get_ne (by decide), hu27.get_ne (by decide), hu26.get_ne (by decide),
              hu25.get_ne (by decide), hu24.get_ne (by decide), hregs23_all.1, hgp])
      (by rw [hu28.get_ne (by decide), hu27.get_ne (by decide), hu26.get_ne (by decide),
              hu25.get_ne (by decide), hu24.get_eq (by decide), h24_23, add_sext_zero])
      (by rw [hu28.get_ne (by decide), hu27.get_ne (by decide), hu26.get_ne (by decide), hu25.get_eq (by decide)])
      (by rw [hu28.get_ne (by decide), hu27.get_ne (by decide), hu26.get_eq (by decide)])
      (by rw [hu28.get_ne (by decide), hu27.get_eq (by decide)])
  have hq29_eq : readU20 s29.getMem (slotAddr s0 dstSlot) =
      readU20 s23.getMem (slotAddr s0 309) / readU20 s19.getMem (slotAddr s0 310) := by
    rw [hq29, readU20_congr (fun j _ => hmem28_eq _), readU20_congr (fun j _ => hmem28_eq _), hT9_23]
  have hr29_eq : readU20 s29.getMem (slotAddr s0 311) =
      readU20 s23.getMem (slotAddr s0 309) % readU20 s19.getMem (slotAddr s0 310) := by
    rw [hr29, readU20_congr (fun j _ => hmem28_eq _), readU20_congr (fun j _ => hmem28_eq _), hT9_23]
  have hregs29_all : SdivRegsPreserved s19 s29 :=
    (((((hregs23_all.of_regUpdate hu24 rfl).of_regUpdate hu25 rfl).of_regUpdate hu26 rfl).of_regUpdate hu27 rfl).of_regUpdate hu28 rfl).trans hregs29.toSdiv
  have hmem29_all : MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s19 s29 :=
    (hmem23_all.of_memEq hmem28_eq).trans (hmem29.subset (by simp))
  have h24_29 : s29.getReg .x24 = word (slotAddr s0 dstSlot) := by
    rw [hregs29.2.2.2.2.2.2.2.2.2.2.1, hu28.get_ne (by decide), hu27.get_ne (by decide),
        hu26.get_ne (by decide), hu25.get_ne (by decide), hu24.get_ne (by decide), h24_23]
  -- 787..797: test if rem (T10 = slot 311) == 0
  obtain ⟨s30, r30, hpc30, hu30⟩ := exec_slot_addr regions 311 hpc29 (by decide) dec_787 dec_788 dec_789 (by decide)
    (hregs29_all.1.trans hgp) (hregs29_all.2.2.1.trans hs0) (by decide) (by decide) (by decide)
  obtain ⟨s31, r31, hpc31, hu31⟩ := exec_addi (regions := regions) hpc30 (by decide) dec_790
  obtain ⟨s32, r32, hpc32, hu32⟩ := exec_addi (regions := regions) hpc31 (by decide) dec_791
  obtain ⟨s33, ror, hpc33, h7_33, hregs33, hmem33⟩ :=
    rdiv_or_loop hv s29 LIMBS (by decide) le_rfl s32 0 hpc32
      (by rw [hu32.get_ne (by decide), hu31.get_ne (by decide), hu30.get_ne (by decide), hregs29_all.1, hgp])
      (by rw [hu32.get_ne (by decide), hu31.get_ne (by decide), hu30.get_eq (by decide)])
      (by rw [hu32.get_ne (by decide), hu31.get_eq (by decide)]; rfl)
      (by rw [hu32.get_eq (by decide)]; rfl)
      (by simp [LIMBS, readUN])
      ((((LeafRegsPreserved.refl s29).of_regUpdate hu30 rfl).of_regUpdate hu31 rfl).of_regUpdate hu32 rfl)
      (fun a => by rw [hu32.2, hu31.2, hu30.2])
  obtain ⟨s34, r34, hpc34, hrg34, hme34⟩ := exec_beq (regions := regions) (tgtIdx := 809) hpc33 (by decide) dec_797 (by decide)
  have hregs34_all : SdivRegsPreserved s19 s34 := (hregs29_all.trans hregs33.toSdiv).of_regEq hrg34
  have hmem34_eq : ∀ a, s34.getMem a = s29.getMem a := fun a => by rw [hme34, hmem33]
  have h24_34 : s34.getReg .x24 = word (slotAddr s0 dstSlot) := by
    rw [hrg34, hregs33.2.2.2.2.2.2.2.2.2.2.1, h24_29]
  have rpre34 : BoundedRuns regions RiscvArtifact.image s19 s34 1074000 1074000 :=
    (r20.thenDo r21 |>.thenDo r22 |>.thenDo rneg1
      |>.thenDo r24 |>.thenDo r25 |>.thenDo r26 |>.thenDo r27 |>.thenDo r28 |>.thenDo rudiv
      |>.thenDo r30 |>.thenDo r31 |>.thenDo r32 |>.thenDo ror |>.thenDo r34).mono (by unfold LIMBS; norm_num) (by unfold LIMBS; norm_num)
  set qN := readU20 s23.getMem (slotAddr s0 309) / readU20 s19.getMem (slotAddr s0 310)
  set rN := readU20 s23.getMem (slotAddr s0 309) % readU20 s19.getMem (slotAddr s0 310)
  have hdivmod : qN * readU20 s19.getMem (slotAddr s0 310) + rN = readU20 s23.getMem (slotAddr s0 309) := by
    have := Nat.div_add_mod (readU20 s23.getMem (slotAddr s0 309)) (readU20 s19.getMem (slotAddr s0 310))
    rw [Nat.mul_comm] at this; exact this
  have hrN_lt : rN < readU20 s19.getMem (slotAddr s0 310) := Nat.mod_lt _ hT9_u_pos
  have hqN_lt : qN + 1 < HALF20 := by
    have h2 : 2 ≤ readU20 s19.getMem (slotAddr s0 310) := by omega
    have h1 : 2 * qN ≤ readU20 s23.getMem (slotAddr s0 309) := by
      calc 2 * qN ≤ readU20 s19.getMem (slotAddr s0 310) * qN := Nat.mul_le_mul_right qN h2
        _ = qN * readU20 s19.getMem (slotAddr s0 310) := Nat.mul_comm _ _
        _ ≤ readU20 s23.getMem (slotAddr s0 309) := by omega
    have hH2 : 2 ≤ HALF20 := by unfold HALF20; exact Nat.le_self_pow (by decide) 2
    omega
  by_cases hr0 : rN = 0
  · have hx7_0 : s33.getReg .x7 = s33.getReg .x0 := by
      rw [show s33.getReg .x0 = 0 from rfl]; exact h7_33.mpr (by rw [hr29_eq]; exact hr0)
    simp only [hx7_0, ↓reduceIte] at hpc34
    obtain ⟨s35, r35, hpc35, hu35⟩ := exec_addi (regions := regions) hpc34 (by decide) dec_809
    obtain ⟨s36, r36, hpc36, hu36⟩ := exec_addi (regions := regions) hpc35 (by decide) dec_810
    obtain ⟨s37, r37, hpc37, hu37⟩ := exec_jal (regions := regions) (tgtIdx := 582) hpc36 (by decide) dec_811 (by decide)
    have hmem37_eq : ∀ a, s37.getMem a = s29.getMem a := fun a => by rw [hu37.2, hu36.2, hu35.2, hmem34_eq]
    obtain ⟨s38, bor38, _, rneg2, hpc38, hregs38, hmem38, hnegSum38⟩ :=
      neg20_spec hv hdstN hdstN (by decide) hpc37 (hu37.get_eq (by decide))
        (by rw [hu37.get_ne (by decide), hu36.get_ne (by decide), hu35.get_ne (by decide), hregs34_all.1, hgp])
        (by rw [hu37.get_ne (by decide), hu36.get_ne (by decide), hu35.get_eq (by decide), h24_34, add_sext_zero])
        (by rw [hu37.get_ne (by decide), hu36.get_eq (by decide), hu35.get_ne (by decide), h24_34, add_sext_zero])
    have hregs38_all : SdivRegsPreserved s19 s38 :=
      (((hregs34_all.of_regUpdate hu35 rfl).of_regUpdate hu36 rfl).of_regUpdate hu37 rfl).trans hregs38.toSdiv
    obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpc38 (by decide) hret dec_812
      (hregs38_all.2.2.2.2.2.2.2.2.2.2.1.trans hs9)
    have hs37_dst : readS20 s37.getMem (slotAddr s0 dstSlot) = (qN : Int) := by
      rw [readS20_congr (fun j _ => hmem37_eq _)]
      exact readS20_of_nat_lt_half hq29_eq (by omega)
    have hfin_val : readS20 fin.getMem (slotAddr s0 dstSlot) = num / den := by
      rw [readS20_congr (fun j _ => hmeF _), readS20_neg_of_u hnegSum38 (by rw [hs37_dst]; omega), hs37_dst]
      have hnum_eq : num = den * (-(qN : Int)) := by
        have h1 : (qN : Int) * (readU20 s19.getMem (slotAddr s0 310) : Int) + (rN : Int) =
            (readU20 s23.getMem (slotAddr s0 309) : Int) := by exact_mod_cast hdivmod
        rw [hr0, hT9_u_eq, hT8_u23_eq] at h1
        have h1' : (qN : Int) * den = -num := by simpa using h1
        calc num = -(-num) := by ring
          _ = -((qN : Int) * den) := by rw [← h1']
          _ = den * (-(qN : Int)) := by ring
      rw [hnum_eq, Int.mul_ediv_cancel_left _ (by omega)]
    have hmemF_all : MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s19 fin :=
      ((hmem29_all.of_memEq hmem37_eq).trans (MemOnlySlots.of_slot (by simp) hmem38)).of_memEq hmeF
    have rfull := rpre34.thenDo r35 |>.thenDo r36 |>.thenDo r37 |>.thenDo rneg2 |>.thenDo rret
    exact ⟨fin, rfull.mono (by norm_num) (by norm_num), hpcF, hregs38_all.of_regEq hrgF, hmemF_all, hfin_val⟩
  · have hx7_ne : s33.getReg .x7 ≠ s33.getReg .x0 := by
      rw [show s33.getReg .x0 = 0 from rfl]; intro h; exact hr0 (by rw [← hr29_eq]; exact h7_33.mp h)
    rw [if_neg hx7_ne] at hpc34
    obtain ⟨s35, r35, hpc35, hu35⟩ := exec_slot_addr regions 312 hpc34 (by decide) dec_798 dec_799 dec_800 (by decide)
      (hregs34_all.1.trans hgp) (hregs34_all.2.2.1.trans hs0) (by decide) (by decide) (by decide)
    obtain ⟨s36, r36, hpc36, hu36⟩ := exec_addi (regions := regions) hpc35 (by decide) dec_801
    obtain ⟨s37, r37, hpc37, hu37⟩ := exec_jal (regions := regions) (tgtIdx := 534) hpc36 (by decide) dec_802 (by decide)
    obtain ⟨s38, rset, hpc38, hregs38, hmem38, hT11_38⟩ :=
      set_i64_spec hv h312N (by decide) hpc37 (hu37.get_eq (by decide))
        (by rw [hu37.get_ne (by decide), hu36.get_ne (by decide), hu35.get_ne (by decide), hregs34_all.1, hgp])
        (by rw [hu37.get_ne (by decide), hu36.get_ne (by decide), hu35.get_eq (by decide)])
        (by rw [hu37.get_ne (by decide), hu36.get_eq (by decide)])
    have hT11_val : readS20 s38.getMem (slotAddr s0 312) = 1 := by
      rw [hT11_38, show s35.getReg .x0 = 0 from rfl]; rfl
    have hregs38_all : SdivRegsPreserved s19 s38 :=
      (((hregs34_all.of_regUpdate hu35 rfl).of_regUpdate hu36 rfl).of_regUpdate hu37 rfl).trans hregs38.toSdiv
    have hmem38_all : MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s19 s38 :=
      (hmem29_all.of_memEq (fun a => by rw [hu37.2, hu36.2, hu35.2, hmem34_eq])).trans
        (MemOnlySlots.of_slot (by simp) hmem38)
    have h24_38 : s38.getReg .x24 = word (slotAddr s0 dstSlot) := by
      rw [hregs38.2.2.2.2.2.2.2.2.2.2.1, hu37.get_ne (by decide), hu36.get_ne (by decide), hu35.get_ne (by decide), h24_34]
    have hdst_38 : readS20 s38.getMem (slotAddr s0 dstSlot) = (qN : Int) := by
      rw [hmem38.readS20_other hv.inMem h312N hdstN (by omega),
          readS20_congr (fun j _ => by rw [hu37.2, hu36.2, hu35.2, hmem34_eq])]
      exact readS20_of_nat_lt_half hq29_eq (by omega)
    obtain ⟨s39, r39, hpc39, hu39⟩ := exec_addi (regions := regions) hpc38 (by decide) dec_803
    obtain ⟨s40, r40, hpc40, hu40⟩ := exec_addi (regions := regions) hpc39 (by decide) dec_804
    obtain ⟨s41, r41, hpc41, hu41⟩ := exec_slot_addr regions 312 hpc40 (by decide) dec_805 dec_806 dec_807 (by decide)
      (by rw [hu40.get_ne (by decide), hu39.get_ne (by decide), hregs38_all.1, hgp])
      (by rw [hu40.get_ne (by decide), hu39.get_ne (by decide), hregs38_all.2.2.1, hs0]) (by decide) (by decide) (by decide)
    obtain ⟨s42, r42, hpc42, hu42⟩ := exec_jal (regions := regions) (tgtIdx := 550) hpc41 (by decide) dec_808 (by decide)
    have hmem42_eq : ∀ a, s42.getMem a = s38.getMem a := fun a => by rw [hu42.2, hu41.2, hu40.2, hu39.2]
    obtain ⟨s43, c43, _, radd4, hpc43, hregs43, hmem43, hsum43⟩ :=
      add20_spec hv hdstN hdstN h312N (by decide) hpc42 (hu42.get_eq (by decide))
        (by rw [hu42.get_ne (by decide), hu41.get_ne (by decide), hu40.get_ne (by decide), hu39.get_ne (by decide), hregs38_all.1, hgp])
        (by rw [hu42.get_ne (by decide), hu41.get_ne (by decide), hu40.get_ne (by decide), hu39.get_eq (by decide), h24_38, add_sext_zero])
        (by rw [hu42.get_ne (by decide), hu41.get_ne (by decide), hu40.get_eq (by decide), hu39.get_ne (by decide), h24_38, add_sext_zero])
        (by rw [hu42.get_ne (by decide), hu41.get_eq (by decide)])
    have hdst_43 : readS20 s43.getMem (slotAddr s0 dstSlot) = (qN : Int) + 1 := by
      have hs42d : readS20 s42.getMem (slotAddr s0 dstSlot) = (qN : Int) := by
        rw [readS20_congr (fun j _ => hmem42_eq _), hdst_38]
      have hs42t : readS20 s42.getMem (slotAddr s0 312) = 1 := by
        rw [readS20_congr (fun j _ => hmem42_eq _), hT11_val]
      have h1 := readS20_add_of_u hsum43 (by rw [hs42d, hs42t]; omega) (by rw [hs42d, hs42t]; exact_mod_cast hqN_lt)
      rw [hs42d, hs42t] at h1; exact h1
    have hregs43_all : SdivRegsPreserved s19 s43 :=
      ((((hregs38_all.of_regUpdate hu39 rfl).of_regUpdate hu40 rfl).of_regUpdate hu41 rfl).of_regUpdate hu42 rfl).trans hregs43.toSdiv
    have hmem43_all : MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s19 s43 :=
      (hmem38_all.of_memEq hmem42_eq).trans (MemOnlySlots.of_slot (by simp) hmem43)
    have h24_43 : s43.getReg .x24 = word (slotAddr s0 dstSlot) := by
      rw [hregs43.2.2.2.2.2.2.2.2.2.2.1, hu42.get_ne (by decide), hu41.get_ne (by decide),
          hu40.get_ne (by decide), hu39.get_ne (by decide), h24_38]
    obtain ⟨s44, r44, hpc44, hu44⟩ := exec_addi (regions := regions) hpc43 (by decide) dec_809
    obtain ⟨s45, r45, hpc45, hu45⟩ := exec_addi (regions := regions) hpc44 (by decide) dec_810
    obtain ⟨s46, r46, hpc46, hu46⟩ := exec_jal (regions := regions) (tgtIdx := 582) hpc45 (by decide) dec_811 (by decide)
    have hmem46_eq : ∀ a, s46.getMem a = s43.getMem a := fun a => by rw [hu46.2, hu45.2, hu44.2]
    obtain ⟨s47, bor47, _, rneg2, hpc47, hregs47, hmem47, hnegSum47⟩ :=
      neg20_spec hv hdstN hdstN (by decide) hpc46 (hu46.get_eq (by decide))
        (by rw [hu46.get_ne (by decide), hu45.get_ne (by decide), hu44.get_ne (by decide), hregs43_all.1, hgp])
        (by rw [hu46.get_ne (by decide), hu45.get_ne (by decide), hu44.get_eq (by decide), h24_43, add_sext_zero])
        (by rw [hu46.get_ne (by decide), hu45.get_eq (by decide), hu44.get_ne (by decide), h24_43, add_sext_zero])
    have hregs47_all : SdivRegsPreserved s19 s47 :=
      (((hregs43_all.of_regUpdate hu44 rfl).of_regUpdate hu45 rfl).of_regUpdate hu46 rfl).trans hregs47.toSdiv
    obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpc47 (by decide) hret dec_812
      (hregs47_all.2.2.2.2.2.2.2.2.2.2.1.trans hs9)
    have hfin_val : readS20 fin.getMem (slotAddr s0 dstSlot) = num / den := by
      rw [readS20_congr (fun j _ => hmeF _)]
      have hs46 : readS20 s46.getMem (slotAddr s0 dstSlot) = (qN : Int) + 1 := by
        rw [readS20_congr (fun j _ => hmem46_eq _)]; exact hdst_43
      have hlo46 : -(HALF20 : Int) < readS20 s46.getMem (slotAddr s0 dstSlot) := by
        rw [hs46]
        exact lt_trans (neg_lt_zero.mpr hHpos) (by positivity)
      rw [readS20_neg_of_u hnegSum47 hlo46, hs46]
      have hdmZ : (qN : Int) * den + (rN : Int) = -num := by
        have h1 : (qN : Int) * (readU20 s19.getMem (slotAddr s0 310) : Int) + (rN : Int) =
            (readU20 s23.getMem (slotAddr s0 309) : Int) := by exact_mod_cast hdivmod
        rw [hT9_u_eq, hT8_u23_eq] at h1; exact h1
      have hnum_decomp : num = (den - (rN : Int)) + (-((qN : Int) + 1)) * den := by linarith only [hdmZ]
      have hr_pos : (0 : Int) < (rN : Int) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hr0)
      have hr_lt : (rN : Int) < den := by rw [← hT9_u_eq]; exact_mod_cast hrN_lt
      have hden_ne : den ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide) hden_ge2)
      rw [hnum_decomp, Int.add_mul_ediv_right _ _ hden_ne,
          Int.ediv_eq_zero_of_lt (sub_nonneg.mpr (le_of_lt hr_lt)) (sub_lt_self den hr_pos), zero_add]
    have hmemF_all : MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s19 fin :=
      ((hmem43_all.of_memEq hmem46_eq).trans (MemOnlySlots.of_slot (by simp) hmem47)).of_memEq hmeF
    have rfull := rpre34.thenDo r35 |>.thenDo r36 |>.thenDo r37 |>.thenDo rset
      |>.thenDo r39 |>.thenDo r40 |>.thenDo r41 |>.thenDo r42 |>.thenDo radd4
      |>.thenDo r44 |>.thenDo r45 |>.thenDo r46 |>.thenDo rneg2 |>.thenDo rret
    exact ⟨fin, rfull.mono (by norm_num) (by norm_num), hpcF, hregs47_all.of_regEq hrgF, hmemF_all, hfin_val⟩

theorem rdiv20_spec {regions : MemoryRegions} {s0 dstSlot aSlot bSlot retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions)
    (hdst : dstSlot < 309) (ha : aSlot < 309) (hb : bSlot < 309)
    (hret : retIdx < 2 ^ 40)
    (hb_pos : 0 < readS20 s.getMem (slotAddr s0 bSlot))
    (h2a_lo : -(HALF20 : Int) ≤ 2 * readS20 s.getMem (slotAddr s0 aSlot))
    (h2a_hi : 2 * readS20 s.getMem (slotAddr s0 aSlot) < (HALF20 : Int))
    (hnum_lo : -(HALF20 : Int) < 2 * readS20 s.getMem (slotAddr s0 aSlot) + readS20 s.getMem (slotAddr s0 bSlot))
    (hnum_hi : 2 * readS20 s.getMem (slotAddr s0 aSlot) + readS20 s.getMem (slotAddr s0 bSlot) < (HALF20 : Int))
    (h2b_hi : 2 * readS20 s.getMem (slotAddr s0 bSlot) < (HALF20 : Int))
    (hpc : s.pc = pcAt 743) (hs9 : s.getReg .x25 = pcAt retIdx)
    (hgp : s.getReg .x3 = word SLOT_BYTES) (hs0 : s.getReg .x8 = word s0)
    (ha0 : s.getReg .x10 = word (slotAddr s0 dstSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 aSlot))
    (ha2 : s.getReg .x12 = word (slotAddr s0 bSlot)) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin 1085000 1085000 ∧
      fin.pc = pcAt retIdx ∧ SdivRegsPreserved s fin ∧
      MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s fin ∧
      readS20 fin.getMem (slotAddr s0 dstSlot) =
        (2 * readS20 s.getMem (slotAddr s0 aSlot) + readS20 s.getMem (slotAddr s0 bSlot)) /
          (2 * readS20 s.getMem (slotAddr s0 bSlot)) := by
  have hdstN : dstSlot < NUM_SLOTS := by unfold NUM_SLOTS; omega
  have h309N : 309 < NUM_SLOTS := by decide
  have h310N : 310 < NUM_SLOTS := by decide
  have h311N : 311 < NUM_SLOTS := by decide
  set num := 2 * readS20 s.getMem (slotAddr s0 aSlot) + readS20 s.getMem (slotAddr s0 bSlot)
  set den := 2 * readS20 s.getMem (slotAddr s0 bSlot)
  obtain ⟨s19, rpre19, hpc19, hregs19, h24_19, hmem19, hT8_19, hT9_19⟩ :=
    rdiv20_setup hv hdst ha hb hb_pos h2a_lo h2a_hi hnum_lo hnum_hi h2b_hi hpc hs9 hgp hs0 ha0 ha1 ha2
  by_cases hneg : num < 0
  · rw [if_pos hneg] at hpc19
    obtain ⟨fin, rneg, hpcF, hregsF, hmemF, hvalF⟩ :=
      rdiv20_neg_branch hv hdst hret hneg hnum_lo (by omega) h2b_hi hT8_19 hT9_19 hpc19
        (hregs19.2.2.2.2.2.2.2.2.2.2.1.trans hs9) (hregs19.1.trans hgp) (hregs19.2.2.1.trans hs0) h24_19
    exact ⟨fin, (rpre19.thenDo rneg).mono (by norm_num) (by norm_num),
      hpcF, hregs19.trans hregsF, hmem19.trans hmemF, hvalF⟩
  · rw [if_neg hneg] at hpc19
    have hnn : 0 ≤ num := by omega
    have hT9_pos19 : 0 < readS20 s19.getMem (slotAddr s0 310) := by rw [hT9_19]; omega
    have ⟨hT9_u_pos, hT9_u_half⟩ := readS20_pos_u_bounds hT9_pos19
    have hT9_u_eq : (readU20 s19.getMem (slotAddr s0 310) : Int) = den := by
      dsimp only [den]; rw [← hT9_19]; exact (readS20_nonneg_eq_readU20 (le_of_lt hT9_pos19)).1
    obtain ⟨s20, r20, hpc20, hu20⟩ := exec_addi (regions := regions) hpc19 (by decide) dec_813
    obtain ⟨s21, r21, hpc21, hu21⟩ := exec_slot_addr regions 311 hpc20 (by decide) dec_814 dec_815 dec_816 (by decide)
      (by rw [hu20.get_ne (by decide), hregs19.1, hgp])
      (by rw [hu20.get_ne (by decide), hregs19.2.2.1, hs0]) (by decide) (by decide) (by decide)
    obtain ⟨s22, r22, hpc22, hu22⟩ := exec_slot_addr regions 309 hpc21 (by decide) dec_817 dec_818 dec_819 (by decide)
      (by rw [hu21.get_ne (by decide), hu20.get_ne (by decide), hregs19.1, hgp])
      (by rw [hu21.get_ne (by decide), hu20.get_ne (by decide), hregs19.2.2.1, hs0]) (by decide) (by decide) (by decide)
    obtain ⟨s23, r23, hpc23, hu23⟩ := exec_slot_addr regions 310 hpc22 (by decide) dec_820 dec_821 dec_822 (by decide)
      (by rw [hu22.get_ne (by decide), hu21.get_ne (by decide), hu20.get_ne (by decide), hregs19.1, hgp])
      (by rw [hu22.get_ne (by decide), hu21.get_ne (by decide), hu20.get_ne (by decide), hregs19.2.2.1, hs0])
      (by decide) (by decide) (by decide)
    obtain ⟨s24, r24, hpc24, hu24⟩ := exec_jal (regions := regions) (tgtIdx := 646) hpc23 (by decide) dec_823 (by decide)
    have hmem24_eq : ∀ a, s24.getMem a = s19.getMem a := fun a => by rw [hu24.2, hu23.2, hu22.2, hu21.2, hu20.2]
    obtain ⟨s25, rudiv, hpc25, hregs25, hmem25, hq25, _⟩ :=
      udiv20_spec hv hdstN h311N h309N h310N (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
        (by rw [readU20_congr (fun j _ => hmem24_eq _)]; exact hT9_u_pos)
        (by rw [readU20_congr (fun j _ => hmem24_eq _)]; exact hT9_u_half)
        hpc24 (hu24.get_eq (by decide))
        (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hu22.get_ne (by decide),
                hu21.get_ne (by decide), hu20.get_ne (by decide), hregs19.1, hgp])
        (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hu22.get_ne (by decide),
                hu21.get_ne (by decide), hu20.get_eq (by decide), h24_19, add_sext_zero])
        (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hu22.get_ne (by decide), hu21.get_eq (by decide)])
        (by rw [hu24.get_ne (by decide), hu23.get_ne (by decide), hu22.get_eq (by decide)])
        (by rw [hu24.get_ne (by decide), hu23.get_eq (by decide)])
    have hregs25_all : SdivRegsPreserved s s25 :=
      (((((hregs19.of_regUpdate hu20 rfl).of_regUpdate hu21 rfl).of_regUpdate hu22 rfl).of_regUpdate hu23 rfl).of_regUpdate hu24 rfl).trans hregs25.toSdiv
    obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret (regions := regions) hpc25 (by decide) hret dec_824
      (hregs25_all.2.2.2.2.2.2.2.2.2.2.1.trans hs9)
    have hT8_nn19 : 0 ≤ readS20 s19.getMem (slotAddr s0 309) := by rw [hT8_19]; exact hnn
    have ⟨hT8_u_eq, hT8_u_half⟩ := readS20_nonneg_eq_readU20 hT8_nn19
    rw [hT8_19] at hT8_u_eq
    have hfin_val : readS20 fin.getMem (slotAddr s0 dstSlot) = num / den := by
      rw [readS20_congr (fun j _ => hmeF _)]
      have hq_nat : readU20 s25.getMem (slotAddr s0 dstSlot) =
          readU20 s19.getMem (slotAddr s0 309) / readU20 s19.getMem (slotAddr s0 310) := by
        rw [hq25, readU20_congr (fun j _ => hmem24_eq _), readU20_congr (fun j _ => hmem24_eq _)]
      have hq_lt : readU20 s19.getMem (slotAddr s0 309) / readU20 s19.getMem (slotAddr s0 310) < HALF20 :=
        (Nat.div_le_self _ _).trans_lt hT8_u_half
      rw [readS20_of_nat_lt_half hq_nat hq_lt]
      dsimp only [num]
      rw [← hT8_u_eq, ← hT9_u_eq]
      exact (Int.natCast_ediv _ _).symm
    have hmemF_all : MemOnlySlots s0 [dstSlot, 309, 310, 311, 312] s fin :=
      ((hmem19.of_memEq hmem24_eq).trans (hmem25.subset (by simp))).of_memEq hmeF
    have rfull := rpre19.thenDo r20 |>.thenDo r21 |>.thenDo r22 |>.thenDo r23 |>.thenDo r24 |>.thenDo rudiv |>.thenDo rret
    exact ⟨fin, rfull.mono (by norm_num) (by norm_num), hpcF, hregs25_all.of_regEq hrgF, hmemF_all, hfin_val⟩

end HermiteSVP.LLL12
