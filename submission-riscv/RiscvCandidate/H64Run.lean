import RiscvCandidate.H64Cols

/-!
The whole quotient loop from word 1849: the `Q < 4` dispatch back to the 32-bit column loop, or packing,
the inverse lift and the packed 64-bit columns. Either way the destination holds the limbs of the exact
quotient and control reaches the trimming code at 1487.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

local notation "W" => (2 ^ 64 : Nat)

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Cycles from word 1849 to the trimming code. -/
def hCycles (E Q : Nat) : Nat :=
  if Q < 4 then 6 + colCycles E 0 Q else 25 + 12 * ((E + 1) / 2) + h64Cols ((E + 1) / 2) 0 ((Q + 1) / 2)

theorem run_quot (Df Rf : ℕ → ℕ) (E Q dest : ℕ) (inv : BitVec 64) (d' q : ℕ) (hd : dest < 280)
    (hQ : 16 + 8 * Q + 8 ≤ 4096) (hQpos : 0 < Q) (hE1 : 1 ≤ E) (hE : E ≤ 256)
    (hD : ∀ j, Df j < B) (hR : ∀ j, Rf j < B) (hDE : ∀ i, E ≤ i → Df i = 0)
    (hinv : Df 0 * inv.toNat % B = 1) (odd : d' % 2 = 1) (hDf : ∀ k, arrVal Df k = d' % B ^ k)
    (hRf : arrVal Rf Q = (q * d') % B ^ Q) (hq : q < B ^ Q)
    (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1849))
    (r3 : state.getReg .x3 = mask32) (r7 : state.getReg .x7 = inv)
    (r11 : state.getReg .x11 = BitVec.ofNat 64 (Df 0))
    (r12 : state.getReg .x12 = dAddr E) (r9 : state.getReg .x9 = dAddr 1)
    (r14 : state.getReg .x14 = qAddr dest 0) (r1 : state.getReg .x1 = qAddr dest Q)
    (memR : ∀ x < Q, state.getMem (qAddr dest x) = BitVec.ofNat 64 (Rf x))
    (memD : ∀ x < E, state.getMem (dAddr x) = BitVec.ofNat 64 (Df x)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ hCycles E Q ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 1487) ∧
      finish.getReg .x14 = qAddr dest Q ∧
      finish.getReg .x1 = state.getMem (workSlot 280) ∧
      (∀ x < Q, finish.getMem (qAddr dest x) = BitVec.ofNat 64 (q / B ^ x % B)) ∧
      (∀ address, (∀ x, x ≤ Q → address ≠ qAddr dest x) →
        (∀ off, 8 ≤ off → off < 4096 → address ≠ wordAddress (workSlot 280) off) →
        finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
        reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
        finish.getReg reg = state.getReg reg) := by
  have hdest : dest < 288 := by omega
  -- jump to the block
  have run0 := run_jal0 state 1849 5412 pc (by decide) rfl
  set s0 := execInstrBr state (.JAL .x0 5412)
  have pc0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 3202) := by rw [jal0_pc, pc]; decide
  obtain ⟨pc1, x4_1, x13_1, mem1, regs1⟩ := hentryEnd_fields s0 pc0
  have run1 := run_hentry s0 pc0
  set s1 := hentryEnd s0
  have k1 : ∀ reg, reg ≠ .x4 → reg ≠ .x13 → s1.getReg reg = state.getReg reg := by
    intro reg h4 h13; rw [regs1 reg h4 h13, jal0_regs]
  have m1 : ∀ a, s1.getMem a = state.getMem a := by intro a; rw [mem1, jal0_mem]
  have small : s1.getReg .x13 = if Q < 4 then (1 : BitVec 64) else 0 := by
    rw [x13_1, jal0_regs, jal0_regs, r1, r14, qAddr_diff dest Q (by omega), small_quot Q (by omega)]
    by_cases h : Q < 4 <;> simp [h]
  by_cases hQ4 : Q < 4
  · -- the 32-bit column loop
    have different : s1.getReg .x13 ≠ s1.getReg .x0 := by rw [small, if_pos hQ4, reg_zero]; decide
    have run2 := run_beq_fall s1 3205 .x13 .x0 _ pc1 (by decide) rfl different
    set s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (3205 + 1)))
    have run3 := run_jal0 s2 3206 (BitVec.ofInt 21 (-5424)) rfl (by decide) rfl
    set s3 := execInstrBr s2 (.JAL .x0 (BitVec.ofInt 21 (-5424)))
    have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 1850) := by
      rw [jal0_pc]
      show BitVec.ofNat 64 (4096 + 4 * (3205 + 1)) + signExtend21 (BitVec.ofInt 21 (-5424)) = _
      decide
    have k3 : ∀ reg, reg ≠ .x4 → reg ≠ .x13 → s3.getReg reg = state.getReg reg := by
      intro reg h4 h13; rw [jal0_regs, reg_pc, k1 reg h4 h13]
    have m3 : ∀ a, s3.getMem a = state.getMem a := by intro a; rw [jal0_mem, mem_pc, m1]
    obtain ⟨s4, steps4, cycles4, run4, cb4, pc4, x14_4, x1_4, qd4, frame4, regs4⟩ :=
      run_columns Df Rf E Q dest inv hd hQ hE1 hE hD hR hDE hinv Q 0 s3 (by omega) hQpos pc3
        (by rw [k3 .x3 (by decide) (by decide), r3]) (by rw [k3 .x7 (by decide) (by decide), r7])
        (by rw [k3 .x11 (by decide) (by decide), r11]) (by rw [k3 .x12 (by decide) (by decide), r12])
        (by rw [k3 .x9 (by decide) (by decide), r9]; simp) (by rw [k3 .x14 (by decide) (by decide), r14])
        (by rw [k3 .x1 (by decide) (by decide), r1])
        (by rw [jal0_regs, reg_pc, x4_1]; rfl)
        (by intro x _ hx; rw [m3, memR x hx]) (by intro x hx; rw [m3, memD x hx])
        (by intro x hx; omega)
    obtain ⟨outDigits, outValue⟩ := column_quotient Df Rf hD hR E inv.toNat Q d' q hE1 hDE odd hinv hDf hRf hq
    refine ⟨s4, _, _, ((run0.thenDo run1).thenDo run2).thenDo (run3.thenDo run4), ?_, pc4, x14_4, ?_, ?_, ?_, ?_⟩
    · unfold hCycles; rw [if_pos hQ4]; omega
    · rw [x1_4, m3]
    · intro x hx
      rw [qd4 x hx, ← arrVal_digit _ outDigits Q x hx, outValue]
    · intro address h1 _
      rw [frame4 address (fun x _ h => h1 x (by omega)), m3]
    · intro reg h1 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14 h15
      rw [regs4 reg h1 h4 h5 h6 h8 h9 h13 h14 h15, k3 reg h4 h13]
  · -- the packed 64-bit path
    have same : s1.getReg .x13 = s1.getReg .x0 := by rw [small, if_neg hQ4]; rfl
    have run2 := run_beq_taken s1 3205 .x13 .x0 _ pc1 (by decide) rfl same
    set s2 := s1.setPC (s1.pc + signExtend13 8)
    have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 3207) := by
      show s1.pc + signExtend13 8 = _; rw [pc1]; decide
    have k2 : ∀ reg, reg ≠ .x4 → reg ≠ .x13 → s2.getReg reg = state.getReg reg := by
      intro reg h4 h13; rw [reg_pc, k1 reg h4 h13]
    obtain ⟨pc3, x9_3, x6_3, x8_3, mem3, regs3⟩ :=
      hgoEnd_fields s2 pc2 (by rw [k2 .x9 (by decide) (by decide), r9])
    have run3 := run_hgo s2 pc2
    set s3 := hgoEnd s2
    have k3 : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 →
        s3.getReg reg = state.getReg reg := by
      intro reg h4 h6 h8 h9 h13; rw [regs3 reg h6 h8 h9, k2 reg h4 h13]
    have m3 : ∀ a, s3.getMem a = state.getMem a := by intro a; rw [mem3, mem_pc, m1]
    set E2 := (E + 1) / 2 with hE2
    obtain ⟨s4, steps4, run4, pc4, x8_4, memP4, frame4, regs4⟩ :=
      run_pack Df E hE hD hDE E2 0 s3 (by omega) (by omega) pc3 (by rw [x9_3]) (by rw [x8_3])
        (by rw [k3 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), r12])
        (by intro x hx; rw [m3, memD x hx]) (by intro j hj; omega)
    have k4 : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
        s4.getReg reg = state.getReg reg := by
      intro reg h4 h5 h6 h8 h9 h13 h15; rw [regs4 reg h5 h8 h9 h13 h15, k3 reg h4 h6 h8 h9 h13]
    have notP : ∀ a, (∀ off, 16 ≤ off → off < 1040 → a ≠ wordAddress (workSlot 280) off) →
        ∀ j < E2, a ≠ pAddr j := fun a h j hj => h (16 + 8 * j) (by omega) (by omega)
    have m4 : ∀ a, (∀ off, 16 ≤ off → off < 1040 → a ≠ wordAddress (workSlot 280) off) →
        s4.getMem a = state.getMem a := fun a h => by rw [frame4 a (notP a h), m3]
    have x6_4 : s4.getReg .x6 = workSlot 280 := by
      rw [regs4 .x6 (by decide) (by decide) (by decide) (by decide) (by decide), x6_3]
    obtain ⟨pc5, x10_5, x11_5, x7_5, x9_5, x6_5, x4_5, x15_5, mem5, regs5⟩ := hpinvEnd_fields s4 pc4 x6_4
    have run5 := run_hpinv s4 pc4 x6_4
    set s5 := hpinvEnd s4
    set Dw := pairF Df with hDw
    have hDw : ∀ j, Dw j < W := pairF_lt Df hD
    have hDwE : ∀ i, E2 ≤ i → Dw i = 0 := by
      intro i hi; show pairF Df i = 0; unfold pairF; rw [hDE _ (by omega), hDE _ (by omega)]; rfl
    have D0 : s4.getMem (pAddr 0) = BitVec.ofNat 64 (Dw 0) := memP4 0 (by omega)
    set inv64 := s5.getReg .x7 with hinv64def
    have hinv64 : Dw 0 * inv64.toNat % W = 1 := by
      rw [x7_5, D0, k4 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), r7]
      apply newton64 _ _ (hDw 0)
      show (Df 0 + Df 1 * B) % B * inv.toNat % B = 1
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hD 0), hinv]
    set M : ℕ → BitVec 64 := fun x => state.getMem (qAddr dest x) with hMdef
    have hM : ∀ x < Q, (M x).toNat < B := by
      intro x hx; show (state.getMem (qAddr dest x)).toNat < B
      rw [memR x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (hR x) (by decide))]; exact hR x
    have ne8 : ∀ x, 16 + 8 * x < 4096 → qAddr dest x ≠ wordAddress (workSlot 280) 8 :=
      fun x hx => slot280_ne_dest dest x 8 hd hx (by norm_num)
    have k5 : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x15 → s5.getReg reg = state.getReg reg := by
      intro reg h4 h5 h6 h7 h8 h9 h10 h11 h13 h15
      rw [regs5 reg h4 h6 h7 h9 h10 h11 h13 h15, k4 reg h4 h5 h6 h8 h9 h13 h15]
    have memP5 : ∀ x < E2, s5.getMem (pAddr x) = BitVec.ofNat 64 (Dw x) := by
      intro x hx
      have ne : pAddr x ≠ wordAddress (workSlot 280) 8 :=
        wordAddress_ne 280 _ _ (by decide) (by omega) (by omega) (by omega)
      rw [mem5, if_neg ne, memP4 x hx]
    obtain ⟨s6, steps6, cycles6, run6, cb6, pc6, x14_6, x1_6, x10_6, x3_6, out6, frame6, regs6⟩ :=
      run_hcols Dw M E2 Q dest inv64 hd (by omega) (by omega) (by omega) hDw hDwE hinv64 hM
        ((Q + 1) / 2) 0 s5 (by omega) (by omega) pc5 rfl (by rw [x10_5, x8_4]) (by rw [x9_5]; congr 1)
        (by rw [x6_5]) (by rw [k5 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), r14])
        (by rw [k5 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), r1])
        (by rw [x4_5]; simp [colRunW]) (by rw [x15_5]; simp [colRunW]) (by intro x hx; omega)
        memP5 (by intro x hx; omega)
        (by
          intro x _ hx
          rw [mem5, if_neg (ne8 x (by omega)),
            m4 _ (fun off _ h2 => slot280_ne_dest dest x off hd (by omega) (by omega))])
    -- the quotient digits
    set Rf' : ℕ → ℕ := fun x => (M x).toNat % B with hRf'
    have hR' : ∀ x, Rf' x < B := fun x => Nat.mod_lt _ B_pos
    have hRfeq : ∀ x < Q, Rf' x = Rf x := by
      intro x hx; show (state.getMem (qAddr dest x)).toNat % B = Rf x
      rw [memR x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le (hR x) (by decide)),
        Nat.mod_eq_of_lt (hR x)]
    have hRf' : arrVal Rf' Q = (q * d') % B ^ Q := by
      rw [arrVal_congr Rf' Rf Q hRfeq, hRf]
    have hpair : rwOf M = pairF Rf' := by funext c; rfl
    obtain ⟨_, digits⟩ := h64_quotient Df Rf' hD hR' E inv64.toNat Q d' q hE1 hDE odd hinv64 hDf hRf' hq
    have x10_5' : s5.getMem (wordAddress (workSlot 280) 8) = state.getReg .x10 := by
      rw [mem5, if_pos rfl, k4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
    have slot0 : s5.getMem (workSlot 280) = state.getMem (workSlot 280) := by
      have h : workSlot 280 ≠ wordAddress (workSlot 280) 8 := by
        have := wordAddress_ne 280 0 8 (by decide) (by decide) (by decide) (by decide)
        rwa [wordAddress_zero'] at this
      rw [mem5, if_neg h, m4 _ (fun off h1 h2 => by
        have := wordAddress_ne 280 0 off (by decide) (by decide) (by omega) (by omega)
        rwa [wordAddress_zero'] at this)]
    refine ⟨s6, _, _, ((((run0.thenDo run1).thenDo run2).thenDo run3).thenDo run4).thenDo (run5.thenDo run6),
      ?_, pc6, x14_6, ?_, ?_, ?_, ?_⟩
    · unfold hCycles; rw [if_neg hQ4, ← hE2]; omega
    · rw [x1_6, slot0]
    · intro x hx
      rw [out6 x (by omega), hpair, digits x hx]
    · intro address h1 h2
      rw [frame6 address (fun x _ h => h1 x (by omega)) (fun x _ h => by
          unfold qpAddr; exact h2 _ (by omega) (by omega)),
        mem5, if_neg (h2 8 le_rfl (by norm_num)),
        m4 address (fun off h3 h4 => h2 off (by omega) (by omega))]
    · intro reg h1 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14 h15
      by_cases h10 : reg = .x10
      · subst h10; rw [x10_6, x10_5']
      · rw [regs6 reg h1 h3 h4 h5 h6 h8 h9 h10 h11 h12 h13 h14 h15,
          k5 reg h4 h5 h6 h7 h8 h9 h10 h11 h13 h15]

/-! ### Monotonicity of the cycle bound -/

theorem h64Cols_monoE {E E' : Nat} (h : E ≤ E') : ∀ n c, h64Cols E c n ≤ h64Cols E' c n
  | 0, _ => le_refl _
  | n + 1, c => by
    simp only [h64Cols]
    have := h64Cols_monoE h n (c + 1)
    have : min c (E - 1) ≤ min c (E' - 1) := by omega
    omega

theorem h64Cols_succ (E : Nat) : ∀ n c, h64Cols E c n ≤ h64Cols E c (n + 1)
  | 0, c => by simp only [h64Cols]; omega
  | n + 1, c => by
    simp only [h64Cols] at *
    have := h64Cols_succ E n (c + 1)
    simp only [h64Cols] at this
    omega

theorem h64Cols_monoN (E : Nat) {n n' : Nat} (h : n ≤ n') (c : Nat) : h64Cols E c n ≤ h64Cols E c n' := by
  induction n' with
  | zero => have : n = 0 := by omega
            subst this; exact le_refl _
  | succ n' ih =>
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · exact (ih (by omega)).trans (h64Cols_succ E n' c)
    · rw [h']

theorem hCycles_monoE {E E' : Nat} (h : E ≤ E') (Q : Nat) : hCycles E Q ≤ hCycles E' Q := by
  unfold hCycles
  split
  · have := colCycles_monoE h Q 0; omega
  · have := h64Cols_monoE (show (E + 1) / 2 ≤ (E' + 1) / 2 by omega) ((Q + 1) / 2) 0
    have : (E + 1) / 2 ≤ (E' + 1) / 2 := by omega
    omega

theorem hCycles_small (E Q : Nat) (hQ : Q < 4) : hCycles E Q ≤ 6 + 84 + 12 * (min 1 (E - 1) + min 2 (E - 1)) := by
  unfold hCycles; rw [if_pos hQ]
  interval_cases Q <;> simp only [colCycles, colStep] <;> omega

theorem hCycles_large (E Q : Nat) (hQ : 4 ≤ Q) : 104 + 12 * ((E + 1) / 2) + 19 * min 1 ((E + 1) / 2 - 1) ≤ hCycles E Q := by
  unfold hCycles; rw [if_neg (by omega)]
  have := h64Cols_monoN ((E + 1) / 2) (show 2 ≤ (Q + 1) / 2 by omega) 0
  simp only [h64Cols] at this
  omega

theorem hCycles_monoN (E : Nat) {Q Q' : Nat} (h : Q ≤ Q') : hCycles E Q ≤ hCycles E Q' := by
  by_cases hQ' : Q' < 4
  · unfold hCycles; rw [if_pos (by omega), if_pos hQ']
    have := colCycles_monoN E h 0; omega
  · by_cases hQ : Q < 4
    · have a := hCycles_small E Q hQ
      have b := hCycles_large E Q' (by omega)
      omega
    · unfold hCycles; rw [if_neg hQ, if_neg hQ']
      have := h64Cols_monoN ((E + 1) / 2) (show (Q + 1) / 2 ≤ (Q' + 1) / 2 by omega) 0
      omega

end HermiteSVP.RiscvCandidate.ExactDiv
