import RiscvCandidate.H64Arith

/-!
The two inner loops of `h64`: packing the divisor window (3210..3221) and the inner product loop of one
column (3238..3250).
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

local notation "W" => (2 ^ 64 : Nat)

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem run_pack (Df : ℕ → ℕ) (E : ℕ) (hE : E ≤ 256) (hD : ∀ j, Df j < B)
    (hDE : ∀ i, E ≤ i → Df i = 0) :
    ∀ (count k : ℕ) (state : State), k + count = (E + 1) / 2 → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 3210) →
      state.getReg .x9 = dAddr (2 * k) → state.getReg .x8 = pAddr k → state.getReg .x12 = dAddr E →
      (∀ x < E, state.getMem (dAddr x) = BitVec.ofNat 64 (Df x)) →
      (∀ j < k, state.getMem (pAddr j) = BitVec.ofNat 64 (pairF Df j)) →
      ∃ finish steps, Runs Program.image state finish steps (12 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 3222) ∧
        finish.getReg .x8 = pAddr ((E + 1) / 2) ∧
        (∀ j < (E + 1) / 2, finish.getMem (pAddr j) = BitVec.ofNat 64 (pairF Df j)) ∧
        (∀ address, (∀ j < (E + 1) / 2, address ≠ pAddr j) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro k state _ h; omega
  | succ count ih =>
    intro k state total _ pc r9 r8 r12 memD memP
    obtain ⟨pc1, x8, x9, mem1, regs1⟩ := hpkEnd_fields state pc
    have run1 := run_hpk state k (by omega) (by omega) pc r9 r8
    have hk : 2 * k < E := by omega
    have word : pkWord state = BitVec.ofNat 64 (pairF Df k) := by
      unfold pkWord pairF
      rw [r9, r12, dAddr_add8, dAddr_ult _ _ (by omega) (by omega), memD _ hk]
      exact pk_value _ _ _ _ (hD _) (hD _) (fun h => memD _ (by simpa using h))
        (fun h => hDE _ (by simpa using h))
    have memP1 : ∀ j < k + 1, (hpkEnd state).getMem (pAddr j) = BitVec.ofNat 64 (pairF Df j) := by
      intro j hj; rw [mem1, r8]
      by_cases hjk : j = k
      · subst hjk; rw [if_pos rfl, word]
      · rw [if_neg (pAddr_ne j k (by omega) (by omega) hjk), memP j (by omega)]
    have memD1 : ∀ x < E, (hpkEnd state).getMem (dAddr x) = BitVec.ofNat 64 (Df x) := by
      intro x hx
      rw [mem1, r8, if_neg (by unfold pAddr; exact slot280_ne_d x (16 + 8 * k) (by omega) (by omega)), memD x hx]
    have x9' : (hpkEnd state).getReg .x9 = dAddr (2 * (k + 1)) := by
      rw [x9, r9, dAddr_add16]; congr 1
    have x8' : (hpkEnd state).getReg .x8 = pAddr (k + 1) := by rw [x8, r8, pAddr_add8]
    have x12' : (hpkEnd state).getReg .x12 = dAddr E := by
      rw [regs1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), r12]
    by_cases last : count = 0
    · subst last
      have notLess : BitVec.ult ((hpkEnd state).getReg .x9) ((hpkEnd state).getReg .x12) = false := by
        rw [x9', x12', dAddr_ult _ _ (by omega) (by omega)]; simp; omega
      have run2 := run_bltu_fall' (hpkEnd state) 3221 .x9 .x12 _ pc1 (by decide) rfl notLess
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x8']; congr 1
      · intro j hj; rw [mem_pc]; exact memP1 j (by omega)
      · intro address h; rw [mem_pc, mem1, r8, if_neg (h k (by omega))]
      · intro reg h5 h8 h9 h13 h15; rw [reg_pc, regs1 reg h5 h8 h9 h13 h15]
    · have less : BitVec.ult ((hpkEnd state).getReg .x9) ((hpkEnd state).getReg .x12) = true := by
        rw [x9', x12', dAddr_ult _ _ (by omega) (by omega)]; simp; omega
      have run2 := run_bltu_taken' (hpkEnd state) 3221 .x9 .x12 _ pc1 (by decide) rfl less
      let s2 := (hpkEnd state).setPC ((hpkEnd state).pc + signExtend13 (BitVec.ofInt 13 (-44)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 3210) := by
        show (hpkEnd state).pc + signExtend13 (BitVec.ofInt 13 (-44)) = _
        rw [pc1]; decide
      obtain ⟨finish, steps, run3, p3, y8, yP, frame3, regs3⟩ :=
        ih (k + 1) s2 (by omega) (by omega) pc2 (by rw [reg_pc, x9']) (by rw [reg_pc, x8'])
          (by rw [reg_pc, x12']) (by intro x hx; rw [mem_pc, memD1 x hx])
          (by intro j hj; rw [mem_pc, memP1 j hj])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 11 + 1 + 12 * count = 12 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, y8, yP, ?_, ?_⟩
      · intro address h; rw [frame3 address h, mem_pc, mem1, r8, if_neg (h k (by omega))]
      · intro reg h5 h8 h9 h13 h15
        rw [regs3 reg h5 h8 h9 h13 h15, reg_pc, regs1 reg h5 h8 h9 h13 h15]

theorem run_hinner (Dw qd : ℕ → ℕ) (c m carry : ℕ) (hm : m ≤ c) (hc : c < 382) (hm2 : m < 128)
    (hD : ∀ j, Dw j < W) (hq : ∀ j, qd j < W) :
    ∀ (count i : ℕ) (state : State), i + count = m → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 3238) →
      state.getReg .x5 = qpAddr (c - 1 - i) → state.getReg .x8 = pAddr (i + 1) →
      state.getReg .x9 = pAddr (m + 1) →
      state.getReg .x4 = BitVec.ofNat 64 (carry + colTermsW Dw qd c i) →
      state.getReg .x15 = BitVec.ofNat 64 ((carry + colTermsW Dw qd c i) / W) →
      state.getReg .x12 = BitVec.ofNat 64 ((carry + colTermsW Dw qd c i) / W / W) →
      (∀ x < c, state.getMem (qpAddr x) = BitVec.ofNat 64 (qd x)) →
      (∀ x, x ≤ m → state.getMem (pAddr x) = BitVec.ofNat 64 (Dw x)) →
      ∃ finish steps, Runs Program.image state finish steps (19 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 3251) ∧
        finish.getReg .x4 = BitVec.ofNat 64 (carry + colTermsW Dw qd c m) ∧
        finish.getReg .x15 = BitVec.ofNat 64 ((carry + colTermsW Dw qd c m) / W) ∧
        finish.getReg .x12 = BitVec.ofNat 64 ((carry + colTermsW Dw qd c m) / W / W) ∧
        (∀ address, finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
          reg ≠ .x15 → finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro i state _ h; omega
  | succ count ih =>
    intro i state total _ pc r5 r8 r9 r4 r15 r12 memQ memD
    obtain ⟨pc1, x4, x15, x12, x5, x8, mem1, regs1⟩ := hinEnd_fields state pc
    have run1 := run_hin state (c - 1 - i) (i + 1) (by omega) (by omega) pc r5 r8
    set V := carry + colTermsW Dw qd c i with hV
    set a := qd (c - (i + 1))
    set b := Dw (i + 1)
    have hA : hinA state = BitVec.ofNat 64 a := by
      unfold hinA; rw [r5, memQ _ (by omega), show c - 1 - i = c - (i + 1) by omega]
    have hB : hinB state = BitVec.ofNat 64 b := by unfold hinB; rw [r8, memD _ (by omega)]
    obtain ⟨e4, e15, e12⟩ := acc3 V a b (hq _) (hD _) (hinA state * hinB state) (hinT state)
      (by rw [hA, hB]) (by unfold hinT hinC1; rw [hA, hB, r4])
    have next : carry + colTermsW Dw qd c (i + 1) = V + a * b := by
      simp only [colTermsW, hV]; ring
    have y4 : (hinEnd state).getReg .x4 = BitVec.ofNat 64 (carry + colTermsW Dw qd c (i + 1)) := by
      rw [x4, r4, e4, next]
    have y15 : (hinEnd state).getReg .x15 = BitVec.ofNat 64 ((carry + colTermsW Dw qd c (i + 1)) / W) := by
      rw [x15, r15, e15, next]
    have y12 : (hinEnd state).getReg .x12 = BitVec.ofNat 64 ((carry + colTermsW Dw qd c (i + 1)) / W / W) := by
      rw [x12, r12, r15, e12, next]
    have y8 : (hinEnd state).getReg .x8 = pAddr (i + 2) := by rw [x8, r8, pAddr_add8]
    have y9 : (hinEnd state).getReg .x9 = pAddr (m + 1) := by
      rw [regs1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), r9]
    by_cases last : count = 0
    · subst last
      have same : (hinEnd state).getReg .x8 = (hinEnd state).getReg .x9 := by
        rw [y8, y9, show i + 2 = m + 1 by omega]
      have run2 := run_bne_fall (hinEnd state) 3250 .x8 .x9 _ pc1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, y4, show i + 1 = m by omega]
      · rw [reg_pc, y15, show i + 1 = m by omega]
      · rw [reg_pc, y12, show i + 1 = m by omega]
      · intro address; rw [mem_pc, mem1]
      · intro reg h3 h4 h5 h8 h11 h12 h13 h15
        rw [reg_pc, regs1 reg h3 h4 h5 h8 h11 h12 h13 h15]
    · have different : (hinEnd state).getReg .x8 ≠ (hinEnd state).getReg .x9 := by
        rw [y8, y9]; exact pAddr_ne _ _ (by omega) (by omega) (by omega)
      have run2 := run_bne_taken (hinEnd state) 3250 .x8 .x9 _ pc1 (by decide) rfl different
      let s2 := (hinEnd state).setPC ((hinEnd state).pc + signExtend13 (BitVec.ofInt 13 (-48)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 3238) := by
        show (hinEnd state).pc + signExtend13 (BitVec.ofInt 13 (-48)) = _
        rw [pc1]; decide
      have y5 : (hinEnd state).getReg .x5 = qpAddr (c - 1 - (i + 1)) := by
        rw [x5, r5, show c - 1 - i = c - 1 - (i + 1) + 1 by omega, qpAddr_sub8]
      obtain ⟨finish, steps, run3, p3, z4, z15, z12, mem3, regs3⟩ :=
        ih (i + 1) s2 (by omega) (by omega) pc2 (by rw [reg_pc, y5]) (by rw [reg_pc, y8])
          (by rw [reg_pc, y9]) (by rw [reg_pc, y4]) (by rw [reg_pc, y15]) (by rw [reg_pc, y12])
          (by intro x hx; rw [mem_pc, mem1, memQ x hx])
          (by intro x hx; rw [mem_pc, mem1, memD x hx])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 18 + 1 + 19 * count = 19 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, z4, z15, z12, ?_, ?_⟩
      · intro address; rw [mem3, mem_pc, mem1]
      · intro reg h3 h4 h5 h8 h11 h12 h13 h15
        rw [regs3 reg h3 h4 h5 h8 h11 h12 h13 h15, reg_pc, regs1 reg h3 h4 h5 h8 h11 h12 h13 h15]

end HermiteSVP.RiscvCandidate.ExactDiv
