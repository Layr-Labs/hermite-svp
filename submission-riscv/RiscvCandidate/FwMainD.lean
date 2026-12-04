import RiscvCandidate.FwMainC

/-!
Wide fused later-row path, main part D: the core from word 4747 (after the size dispatch) to the return jump.
-/
namespace HermiteSVP.RiscvCandidate.Fw

open Fz Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem ne_lit (j c : Nat) (hj : j < 4096) (hc : c < 4096) (h : j ≠ c) (x y : BitVec 64)
    (hx : BitVec.ofNat 64 (2195456 + j) = x) (hy : BitVec.ofNat 64 (2195456 + c) = y) : x ≠ y := by
  rw [← hx, ← hy]; exact lit_ne_lit j c hj hc h

theorem far280 (x : Nat) (hx : 2195456 + 4096 ≤ x) (hx2 : x < 2 ^ 64) :
    ∀ off < 4096, BitVec.ofNat 64 x ≠ wordAddress (workSlot 280) off := by
  intro off ho e; rw [w280_lit] at e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem temp_ne (j : Nat) (hj : j < 184 ∨ (304 ≤ j ∧ j < 4096)) (x : BitVec 64) (hx : BitVec.ofNat 64 (2195456 + j) = x) :
    ∀ k < 15, x ≠ BitVec.ofNat 64 (2195640 + 8 * k) := by
  intro k hk e; rw [← hx] at e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem slot_temp (P : Nat) (hP : P < 288) (h280 : P ≠ 280) (off : Nat) (ho : off < 4096) :
    ∀ k < 15, wordAddress (workSlot P) off ≠ BitVec.ofNat 64 (2195640 + 8 * k) := by
  intro k hk e
  exact away_slot P 280 hP (by norm_num) h280 off ho (184 + 8 * k) (by omega)
    (e.trans (by rw [w280_lit]; congr 1; omega))

theorem slot_320 (P : Nat) (hP : P < 288) (h280 : P ≠ 280) (off : Nat) (ho : off < 4096) :
    wordAddress (workSlot P) off ≠ 2195776#64 := fun e =>
  away_slot P 280 hP (by norm_num) h280 off ho 320 (by norm_num) (e.trans (by decide))

set_option maxRecDepth 200000 in
theorem run_wideCore (s0 : State) (pd pe pa pb : Nat) (hpd : pd < 288) (hpe : pe < 288) (hpa : pa < 288)
    (hpb : pb < 288) (hab : pa ≠ pb) (d280 : pd ≠ 280) (e280 : pe ≠ 280) (a280 : pa ≠ 280) (b280 : pb ≠ 280)
    (n1 n2 n3 n4 n5 : Bool) (L1 L2 L3 L4 L5 L6 : List Nat)
    (pc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 4747))
    (r25 : s0.getReg .x25 = workSlot pd) (r26 : s0.getReg .x26 = workSlot pe) (r13 : s0.getReg .x13 = workSlot 274)
    (r27 : s0.getReg .x27 = workSlot pa) (r28 : s0.getReg .x28 = workSlot pb) (r14 : s0.getReg .x14 = workSlot 273)
    (r3 : s0.getReg .x3 = BitVec.ofNat 64 L1.length) (r4 : s0.getReg .x4 = BitVec.ofNat 64 L2.length)
    (r5 : s0.getReg .x5 = BitVec.ofNat 64 L3.length) (r6 : s0.getReg .x6 = BitVec.ofNat 64 L4.length)
    (r7 : s0.getReg .x7 = BitVec.ofNat 64 L5.length) (r8 : s0.getReg .x8 = BitVec.ofNat 64 L6.length)
    (st1 : Stores s0 (workSlot pd) n1 L1) (st2 : Stores s0 (workSlot pe) n2 L2) (st3 : Stores s0 (workSlot 274) n3 L3)
    (st4 : Stores s0 (workSlot pa) n4 L4) (st5 : Stores s0 (workSlot pb) n5 L5) (st6 : Stores s0 (workSlot 273) false L6)
    (l1 : L1.length ≤ 6) (l2 : L2.length ≤ 6) (l3 : L3.length ≤ 4) (l4 : L4.length ≤ 6) (l5 : L5.length ≤ 6)
    (l6 : L6.length ≤ 4) (pdig : ExactDiv.PreparedDigits s0 273 L6)
    (div1 : (limbValue L6 : Int) ∣ signedLimbValue n1 L1 * signedLimbValue n4 L4 +
      signedLimbValue n3 L3 * signedLimbValue n5 L5)
    (div2 : (limbValue L6 : Int) ∣ signedLimbValue n2 L2 * signedLimbValue n5 L5 -
      signedLimbValue n3 L3 * signedLimbValue n4 L4)
    (cap1 : ((signedLimbValue n1 L1 * signedLimbValue n4 L4 + signedLimbValue n3 L3 * signedLimbValue n5 L5) /
      (limbValue L6 : Int)).natAbs < 2 ^ 180)
    (cap2 : ((signedLimbValue n2 L2 * signedLimbValue n5 L5 - signedLimbValue n3 L3 * signedLimbValue n4 L4) /
      (limbValue L6 : Int)).natAbs < 2 ^ 180) :
    ∃ fin steps cycles, Runs Program.image s0 fin steps cycles ∧ cycles ≤ 932 ∧
      fin.pc = BitVec.ofNat 64 (4096 + 4 * 481) ∧
      (∀ reg, MainRegister reg → fin.getReg reg = s0.getReg reg) ∧
      StoresInt fin (workSlot pb) ((signedLimbValue n1 L1 * signedLimbValue n4 L4 +
        signedLimbValue n3 L3 * signedLimbValue n5 L5) / (limbValue L6 : Int)) ∧
      StoresInt fin (workSlot pa) ((signedLimbValue n2 L2 * signedLimbValue n5 L5 -
        signedLimbValue n3 L3 * signedLimbValue n4 L4) / (limbValue L6 : Int)) ∧
      (∀ address, (∀ off < 4096, address ≠ wordAddress (workSlot 280) off) →
        (∀ off < 4096, address ≠ wordAddress (workSlot pb) off) →
        (∀ off < 4096, address ≠ wordAddress (workSlot pa) off) → fin.getMem address = s0.getMem address) := by
  obtain ⟨s4, runW, pc4, Wd, Wa, Wb, We, WB, WD0, WD1, Wz, pk1a, pk1b, pk2a, pk2b, x10_4, mem4, regs4⟩ :=
    wideLoads s0 pd pe pa pb hpd hpe hpa hpb d280 e280 a280 b280 n1 n2 n3 n4 n5 L1 L2 L3 L4 L5 L6 pc r25 r26 r13
      r27 r28 r14 r3 r4 r5 r6 r7 r8 st1 st2 st3 st4 st5 st6 l1 l2 l3 l4 l5 l6
  obtain ⟨ia, tz, hia, htz, -, cT, cA, hdvd, hodd, hinv⟩ := prep_wide s0 L6 st6 pdig l6
  set D := limbValue L6 with hDdef
  set Vd := limbValue L1
  set Ve := limbValue L2
  set VB := limbValue L3
  set Va := limbValue L4
  set Vb := limbValue L5
  have hD : w2v (s4.getMem 2195568#64) (s4.getMem 2195576#64) = D := w2v_of s0 _ false L6 st6 l6 _ _ WD0 WD1
  have away4 : ∀ x, (∀ off < 4096, x ≠ wordAddress (workSlot 280) off) → s4.getMem x = s0.getMem x := by
    intro x h
    exact mem4 x (fun k hk => out280 x h (8 * k) (by omega) _ rfl) (out280 x h 304 (by norm_num) _ (by decide))
      (out280 x h 312 (by norm_num) _ (by decide))
  have C0 : s4.getMem 2203640#64 = BitVec.ofNat 64 tz := by
    rw [away4 _ (far280 2203640 (by norm_num) (by norm_num)), ← c4088, cT]
  have C1 : s4.getMem 2203632#64 = wordAddress (workSlot 273) (16 + 8 * ia) := by
    rw [away4 _ (far280 2203632 (by norm_num) (by norm_num)), ← c4080, cA]
  have C2 : s4.getMem 2203608#64 = s0.getMem ExactDiv.inv64Addr := by
    rw [away4 _ (far280 2203608 (by norm_num) (by norm_num)), ← c4056]
  set tt := 32 * ia + tz with htt_def
  have htt : tt < 128 := by omega
  have hjw : tt / 64 ≤ 1 := by omega
  have hsh : tt % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have SW := shift_word4 ia tz hia htz
  obtain ⟨tb1, tb2, tb3⟩ := t_bits tt htt
  -- K1: divisor shift and inverse
  have x14_4 : s4.getReg .x14 = 2166784#64 := by rw [regs4 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r14, W273]
  have runK1 := run_w3K1 s4 pc4 (by rw [x10_4, ST_lit])
  obtain ⟨pcK1, -, -, -, x13K1, x14K1, x15K1, memK1, regsK1⟩ := w3K1_fields s4 x14_4 x10_4
  set s5 := w3K1End s4
  have x13' : s5.getReg .x13 = BitVec.ofNat 64 (tt % 64) := by rw [x13K1, C0, C1, SW, tb2]
  have x14' : s5.getReg .x14 = BitVec.ofNat 64 (63 - tt % 64) := by rw [x14K1, C0, C1, SW, tb3]
  have x15' : s5.getReg .x15 = 2195456#64 + BitVec.ofNat 64 (8 * (tt / 64)) := by rw [x15K1, C0, C1, SW, tb1]
  have x10_5 : s5.getReg .x10 = 2195456#64 := by rw [regsK1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x10_4]
  have x28_5 : s5.getReg .x28 = workSlot pb := by rw [regsK1 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), regs4 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r28]
  have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 4960) := by rw [pcK1, pc4]; decide
  have k5 : ∀ x : BitVec 64, x ≠ 2195608#64 → x ≠ 2195600#64 → x ≠ 2195592#64 → x ≠ 2195616#64 →
      s5.getMem x = s4.getMem x := by
    intro x h1 h2 h3 h4; rw [memK1, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  -- K2: odd part of the divisor
  have r15K : s5.getReg .x15 = wordAddress (workSlot 280) (8 * (tt / 64)) := by
    rw [x15', w280_lit, BitVec.ofNat_add_ofNat]
  have runK2 := run_w3K2 s5 (tt / 64) hjw pc5 r15K (by rw [x10_5, ST_lit])
  obtain ⟨pcK2, x3K2, x4K2, x5K2, x8K2, x9K2, memK2, regsK2⟩ := w3K2_fields s5 _ _ x15' x10_5 x28_5
  set s6 := w3K2End s5
  have k6 : ∀ x : BitVec 64, x ≠ 2195632#64 → x ≠ 2195624#64 → s6.getMem x = s5.getMem x := by
    intro x h1 h2; rw [memK2, if_neg h1, if_neg h2]
  have k64 : ∀ x : BitVec 64, ∀ j, j < 136 → BitVec.ofNat 64 (2195456 + j) = x → s6.getMem x = s4.getMem x := by
    intro x j hj hx
    rw [k6 x (ne_lit j 176 (by omega) (by norm_num) (by omega) _ _ hx (by decide)) (ne_lit j 168 (by omega) (by norm_num) (by omega) _ _ hx (by decide)),
      k5 x (ne_lit j 152 (by omega) (by norm_num) (by omega) _ _ hx (by decide)) (ne_lit j 144 (by omega) (by norm_num) (by omega) _ _ hx (by decide))
        (ne_lit j 136 (by omega) (by norm_num) (by omega) _ _ hx (by decide)) (ne_lit j 160 (by omega) (by norm_num) (by omega) _ _ hx (by decide))]
  have K136 : s6.getMem 2195592#64 = BitVec.ofNat 64 (8 * (tt / 64)) := by
    rw [k6 _ (by decide) (by decide), memK1]; simp only [↓reduceIte, BitVec.reduceEq]; rw [C0, C1, SW, tb1]
  have K144 : s6.getMem 2195600#64 = BitVec.ofNat 64 (tt % 64) := by
    rw [k6 _ (by decide) (by decide), memK1]; simp only [↓reduceIte, BitVec.reduceEq]; rw [C0, C1, SW, tb2]
  have K152 : s6.getMem 2195608#64 = BitVec.ofNat 64 (63 - tt % 64) := by
    rw [k6 _ (by decide) (by decide), memK1]; simp only [↓reduceIte, BitVec.reduceEq]; rw [C0, C1, SW, tb3]
  have K160 : s6.getMem 2195616#64 = s0.getMem ExactDiv.inv64Addr := by
    rw [k6 _ (by decide) (by decide), memK1]; simp only [↓reduceIte, BitVec.reduceEq]; rw [C2]
  obtain ⟨dr0, dr1⟩ := den_read s5 (tt / 64) hjw
  have ho : w2v (s6.getMem 2195624#64) (s6.getMem 2195632#64) = D / 2 ^ tt := by
    rw [memK2, memK2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [x13', x14']
    have e := odd_parts (s5.getMem 2195568#64) (s5.getMem 2195576#64) (s5.getMem 2195584#64)
      (by rw [k5 _ (by decide) (by decide) (by decide) (by decide), Wz]) (tt / 64) (tt % 64) hjw hsh _ _ dr0 dr1
    rw [e, k5 _ (by decide) (by decide) (by decide) (by decide), k5 _ (by decide) (by decide) (by decide) (by decide), hD, show 64 * (tt / 64) + tt % 64 = tt by omega]
  have o0v : (s6.getMem 2195624#64).toNat = D / 2 ^ tt % 2 ^ 64 := by
    rw [← ho]; unfold w2v; have := (s6.getMem 2195624#64).isLt; omega
  have hinv6 : (s6.getMem 2195624#64).toNat * (s6.getMem 2195616#64).toNat % 2 ^ 64 = 1 := by
    rw [o0v, K160]; exact hinv
  have hDo : 2 ^ (64 * (tt / 64) + tt % 64) * (D / 2 ^ tt) = D := by
    rw [show 64 * (tt / 64) + tt % 64 = tt by omega]; exact Nat.mul_div_cancel' hdvd
  have pc6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * 4974) := by rw [pcK2, pc5]; decide
  -- first call
  set s7 := execInstrBr s6 (.JAL .x1 36)
  have runJ1 : Runs Program.image s6 s7 1 1 :=
    Runs.ordinary (fetch_fast Program.image s6 4974 (.base (.JAL .x1 36)) (by decide) pc6 (by rfl)) (by rfl)
  have pc7 : s7.pc = BitVec.ofNat 64 (4096 + 4 * 4983) := by rw [jal1_pc, pc6]; decide
  have x1_7 : s7.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 4975) := by rw [jal1_x1, pc6]; decide
  have m7 : ∀ x, s7.getMem x = s6.getMem x := fun x => jal1_mem s6 _ x
  have N1eq : signedLimbValue n1 L1 * signedLimbValue n4 L4 + signedLimbValue n3 L3 * signedLimbValue n5 L5 =
      svi (n1 ^^ n4) (((Vd * Va : Nat) : Int) + (if ((n1 ^^ n4) != (n3 ^^ n5)) then -1 else 1) * ((VB * Vb : Nat) : Int)) := by
    rw [← sv_comb, sv_mul, sv_mul, sv_signed, sv_signed, sv_signed, sv_signed]
  have N2eq : signedLimbValue n2 L2 * signedLimbValue n5 L5 - signedLimbValue n3 L3 * signedLimbValue n4 L4 =
      svi (n2 ^^ n5) (((Ve * Vb : Nat) : Int) + (if ((n2 ^^ n5) != !(n3 ^^ n4)) then -1 else 1) * ((VB * Va : Nat) : Int)) := by
    rw [← sv_comb, sv_mul, sv_not, sv_mul, sv_signed, sv_signed, sv_signed, sv_signed]; ring
  rw [N1eq] at div1 cap1 ⊢
  rw [N2eq] at div2 cap2 ⊢
  have dz1 := svi_dvd _ _ _ div1
  have dz2 := svi_dvd _ _ _ div2
  rw [svi_div _ _ _ dz1] at cap1 ⊢; rw [svi_natAbs] at cap1
  rw [svi_div _ _ _ dz2] at cap2 ⊢; rw [svi_natAbs] at cap2
  have g7 : ∀ x : BitVec 64, ∀ j, j < 136 → BitVec.ofNat 64 (2195456 + j) = x → s7.getMem x = s4.getMem x :=
    fun x j hj hx => (m7 x).trans (k64 x j hj hx)
  obtain ⟨f1, kr1, cr1, runR1, cr1le, pcR1, stR1, memR1, regsR1⟩ :=
    run_wideRoutine s7 0 3 6 pb (tt / 64) (tt % 64) (D / 2 ^ tt) (by norm_num) (by norm_num) (by norm_num) hpb hjw
      hsh ((n1 ^^ n4) != (n3 ^^ n5)) (n1 ^^ n4) _ cap1 pc7
      (by rw [jal1_reg _ _ _ (by decide), x3K2]; decide) (by rw [jal1_reg _ _ _ (by decide), x4K2]; decide)
      (by rw [jal1_reg _ _ _ (by decide), x5K2]; decide)
      (by rw [jal1_reg _ _ _ (by decide), x8K2, k5 _ (by decide) (by decide) (by decide) (by decide)]; exact pk1a)
      (by rw [jal1_reg _ _ _ (by decide), x8K2, k5 _ (by decide) (by decide) (by decide) (by decide)]; exact pk1b)
      (by rw [jal1_reg _ _ _ (by decide), x9K2])
      (by rw [m7]; exact K136) (by rw [m7]; exact K144) (by rw [m7]; exact K152)
      (by rw [m7, m7]; exact hinv6) (by rw [m7, m7]; exact ho) hodd
      (by
        rw [show wordAddress (workSlot 280) (8 * 0) + 8#64 = 2195464#64 by decide,
          show wordAddress (workSlot 280) (8 * 0) + 16#64 = 2195472#64 by decide,
          show wordAddress (workSlot 280) (8 * 0) = 2195456#64 by decide,
          show wordAddress (workSlot 280) (8 * 3) + 8#64 = 2195488#64 by decide,
          show wordAddress (workSlot 280) (8 * 3) + 16#64 = 2195496#64 by decide,
          show wordAddress (workSlot 280) (8 * 3) = 2195480#64 by decide,
          show wordAddress (workSlot 280) (8 * 6) + 8#64 = 2195512#64 by decide,
          show wordAddress (workSlot 280) (8 * 6) + 16#64 = 2195520#64 by decide,
          show wordAddress (workSlot 280) (8 * 6) = 2195504#64 by decide,
          g7 2195456#64 0 (by norm_num) (by decide), g7 2195464#64 8 (by norm_num) (by decide), g7 2195472#64 16 (by norm_num) (by decide),
          g7 2195480#64 24 (by norm_num) (by decide), g7 2195488#64 32 (by norm_num) (by decide), g7 2195496#64 40 (by norm_num) (by decide),
          g7 2195504#64 48 (by norm_num) (by decide), g7 2195512#64 56 (by norm_num) (by decide), g7 2195520#64 64 (by norm_num) (by decide),
          g7 2195552#64 96 (by norm_num) (by decide), g7 2195560#64 104 (by norm_num) (by decide), Wd, Wa, Wb, WB, hDo]
        exact (Int.mul_ediv_cancel' dz1).symm)
  have pcF1 : f1.pc = BitVec.ofNat 64 (4096 + 4 * 4975) := by rw [pcR1, x1_7]; decide
  have reg71 : ∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
      reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      f1.getReg reg = s0.getReg reg := by
    intro reg h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    rw [regsR1 reg h3 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 h15, jal1_reg _ _ _ h1, regsK2 reg h3 h4 h5 h8 h9,
      regsK1 reg h9 h11 h12 h13 h14 h15, regs4 reg h1 h3 h4 h5 h6 h7 h8 h10 h11 h12]
  -- second call
  have runA2 := run_w3A2 f1 pcF1
  obtain ⟨pcA2, x3A2, x4A2, x5A2, x8A2, x9A2, -, memA2, regsA2⟩ :=
    w3A2_fields f1 (workSlot pa) (by rw [reg71 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r27])
  set s8 := w3A2End f1
  have pc8 : s8.pc = BitVec.ofNat 64 (4096 + 4 * 4981) := by rw [pcA2, pcF1]; decide
  set s9 := execInstrBr s8 (.JAL .x1 8)
  have runJ2 : Runs Program.image s8 s9 1 1 :=
    Runs.ordinary (fetch_fast Program.image s8 4981 (.base (.JAL .x1 8)) (by decide) pc8 (by rfl)) (by rfl)
  have pc9 : s9.pc = BitVec.ofNat 64 (4096 + 4 * 4983) := by rw [jal1_pc, pc8]; decide
  have x1_9 : s9.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 4982) := by rw [jal1_x1, pc8]; decide
  have k97 : ∀ x : BitVec 64, ∀ j, j < 184 → BitVec.ofNat 64 (2195456 + j) = x → s9.getMem x = s7.getMem x := by
    intro x j hj hx
    rw [jal1_mem, memA2, memR1 x (w280_away pb hpb b280 j (by omega) x (by rw [w280_lit]; exact hx))
      (temp_ne j (Or.inl hj) x hx) (ne_lit j 320 (by omega) (by norm_num) (by omega) _ _ hx (by decide))]
  have g9 : ∀ x : BitVec 64, ∀ j, j < 136 → BitVec.ofNat 64 (2195456 + j) = x → s9.getMem x = s4.getMem x :=
    fun x j hj hx => (k97 x j (by omega) hx).trans (g7 x j hj hx)
  have h9 : ∀ x : BitVec 64, ∀ j, j < 184 → BitVec.ofNat 64 (2195456 + j) = x → s9.getMem x = s6.getMem x :=
    fun x j hj hx => (k97 x j hj hx).trans (m7 x)
  obtain ⟨f2, kr2, cr2, runR2, cr2le, pcR2, stR2, memR2, regsR2⟩ :=
    run_wideRoutine s9 9 6 3 pa (tt / 64) (tt % 64) (D / 2 ^ tt) (by norm_num) (by norm_num) (by norm_num) hpa hjw
      hsh ((n2 ^^ n5) != !(n3 ^^ n4)) (n2 ^^ n5) _ cap2 pc9
      (by rw [jal1_reg _ _ _ (by decide), x3A2]; decide) (by rw [jal1_reg _ _ _ (by decide), x4A2]; decide)
      (by rw [jal1_reg _ _ _ (by decide), x5A2]; decide)
      (by rw [jal1_reg _ _ _ (by decide), x8A2, memR1 _ (w280_away pb hpb b280 312 (by norm_num) _ (by decide))
          (temp_ne 312 (Or.inr ⟨by norm_num, by norm_num⟩) _ (by decide)) (by decide), m7, k6 _ (by decide) (by decide),
          k5 _ (by decide) (by decide) (by decide) (by decide)]; exact pk2a)
      (by rw [jal1_reg _ _ _ (by decide), x8A2, memR1 _ (w280_away pb hpb b280 312 (by norm_num) _ (by decide))
          (temp_ne 312 (Or.inr ⟨by norm_num, by norm_num⟩) _ (by decide)) (by decide), m7, k6 _ (by decide) (by decide),
          k5 _ (by decide) (by decide) (by decide) (by decide)]; exact pk2b)
      (by rw [jal1_reg _ _ _ (by decide), x9A2])
      (by rw [h9 _ 136 (by norm_num) (by decide)]; exact K136)
      (by rw [h9 _ 144 (by norm_num) (by decide)]; exact K144)
      (by rw [h9 _ 152 (by norm_num) (by decide)]; exact K152)
      (by rw [h9 _ 168 (by norm_num) (by decide), h9 _ 160 (by norm_num) (by decide)]; exact hinv6)
      (by rw [h9 _ 168 (by norm_num) (by decide), h9 _ 176 (by norm_num) (by decide)]; exact ho) hodd
      (by
        rw [show wordAddress (workSlot 280) (8 * 9) + 8#64 = 2195536#64 by decide,
          show wordAddress (workSlot 280) (8 * 9) + 16#64 = 2195544#64 by decide,
          show wordAddress (workSlot 280) (8 * 9) = 2195528#64 by decide,
          show wordAddress (workSlot 280) (8 * 6) + 8#64 = 2195512#64 by decide,
          show wordAddress (workSlot 280) (8 * 6) + 16#64 = 2195520#64 by decide,
          show wordAddress (workSlot 280) (8 * 6) = 2195504#64 by decide,
          show wordAddress (workSlot 280) (8 * 3) + 8#64 = 2195488#64 by decide,
          show wordAddress (workSlot 280) (8 * 3) + 16#64 = 2195496#64 by decide,
          show wordAddress (workSlot 280) (8 * 3) = 2195480#64 by decide,
          g9 2195528#64 72 (by norm_num) (by decide), g9 2195536#64 80 (by norm_num) (by decide), g9 2195544#64 88 (by norm_num) (by decide),
          g9 2195480#64 24 (by norm_num) (by decide), g9 2195488#64 32 (by norm_num) (by decide), g9 2195496#64 40 (by norm_num) (by decide),
          g9 2195504#64 48 (by norm_num) (by decide), g9 2195512#64 56 (by norm_num) (by decide), g9 2195520#64 64 (by norm_num) (by decide),
          g9 2195552#64 96 (by norm_num) (by decide), g9 2195560#64 104 (by norm_num) (by decide), We, Wa, Wb, WB, hDo]
        exact (Int.mul_ediv_cancel' dz2).symm)
  -- return jump
  have pcF : f2.pc = BitVec.ofNat 64 (4096 + 4 * 4982) := by rw [pcR2, x1_9]; decide
  set fin := execInstrBr f2 (.JAL .x0 (BitVec.ofInt 21 (-18004)))
  have runF : Runs Program.image f2 fin 1 1 := AddSubWide.run_jal f2 4982 _ pcF (by decide) rfl
  have pcFin : fin.pc = BitVec.ofNat 64 (4096 + 4 * 481) := by rw [AddSubWide.jal_pc, pcF]; decide
  have runAll := ((((((((runW.thenDo runK1).thenDo runK2).thenDo runJ1).thenDo runR1).thenDo runA2).thenDo runJ2).thenDo
    runR2).thenDo runF)
  refine ⟨fin, _, _, runAll, by omega, pcFin, ?_, ?_, ?_, ?_⟩
  · intro reg h
    obtain ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := main_ne reg h
    rw [AddSubWide.jal_regs, regsR2 reg h3 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 h15, jal1_reg _ _ _ h1,
      regsA2 reg h3 h4 h5 h8 h9 h10, reg71 reg h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15]
  · refine stR1.frame (fun off ho => ?_)
    rw [AddSubWide.jal_mem, memR2 _ (away_slot pb pa hpb hpa (Ne.symm hab) off ho) (slot_temp pb hpb b280 off ho)
      (slot_320 pb hpb b280 off ho), jal1_mem, memA2]
  · exact stR2.frame (fun off ho => AddSubWide.jal_mem f2 _ _)
  · intro x h280 hpb' hpa'
    have t15 : ∀ k < 15, x ≠ BitVec.ofNat 64 (2195640 + 8 * k) := fun k hk =>
      out280 x h280 (184 + 8 * k) (by omega) _ (by congr 1; omega)
    have n320 : x ≠ 2195776#64 := out280 x h280 320 (by norm_num) _ (by decide)
    rw [AddSubWide.jal_mem, memR2 x hpa' t15 n320, jal1_mem, memA2, memR1 x hpb' t15 n320, jal1_mem,
      memK2, if_neg (out280 x h280 176 (by norm_num) _ (by decide)), if_neg (out280 x h280 168 (by norm_num) _ (by decide)),
      memK1, if_neg (out280 x h280 152 (by norm_num) _ (by decide)), if_neg (out280 x h280 144 (by norm_num) _ (by decide)),
      if_neg (out280 x h280 136 (by norm_num) _ (by decide)), if_neg (out280 x h280 160 (by norm_num) _ (by decide)),
      away4 x h280]

end HermiteSVP.RiscvCandidate.Fw
