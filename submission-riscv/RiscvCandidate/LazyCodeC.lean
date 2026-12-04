import RiscvCandidate.LazyCodeB

/-!
Lazy catch-up, part C: normalisation of the raw words (4508..4518), the sign dispatch, the
positive tail with its backward length scan, the negative tail (zero scan, first nonzero digit,
complement loop, top digit), and the final length/sign write (4555..4563).
-/
namespace HermiteSVP.RiscvCandidate.Lazy

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv Axpy
open ExactDivMath AxpyMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Closed form of the negative second pass -/

theorem p2_neg_closed (D : ℕ → ℕ) (hD : ∀ x, D x < B) (f : ℕ) (hz : ∀ x < f, D x = 0) (hf : D f ≠ 0) :
    ∀ n, f < n → (p2 D true n).2 = -1 ∧
      ∀ x < n, (p2 D true n).1 x = if x < f then 0 else if x = f then B - D f else B - 1 - D x := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨s1, s2, s3⟩ := p2_true_step D n (hD n)
    have dn := hD n
    rw [B_eq] at dn
    by_cases h : n = f
    · subst h
      obtain ⟨z1, z2⟩ := p2_true_zero D n hz
      rw [z2] at s1 s2
      refine ⟨by rw [s2]; omega, ?_⟩
      intro x hx
      by_cases hxn : x = n
      · subst hxn; rw [s1, B_eq]; simp; omega
      · rw [s3 x (by omega), z1 x (by omega), if_pos (by omega)]
    · obtain ⟨c, d⟩ := ih (by omega)
      rw [c] at s1 s2
      refine ⟨by rw [s2]; omega, ?_⟩
      intro x hx
      by_cases hxn : x = n
      · subst hxn; rw [s1, if_neg (by omega), if_neg h, B_eq]; omega
      · rw [s3 x (by omega), d x (by omega)]

/-! ### Normalisation setup (4508..4511) -/

def nsInstructions : List Instr := [.ADDI .x6 .x10 16, .ADDI .x4 .x0 0, .ADDI .x3 .x0 (-1), .SRLI .x3 .x3 32]

theorem ns_fields (st : State) (T : Nat) (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4508))
    (r10 : st.getReg .x10 = workSlot T) :
    (nsInstructions.foldl execInstrBr st).pc = BitVec.ofNat 64 (4096 + 4 * 4512) ∧
    (nsInstructions.foldl execInstrBr st).getReg .x6 = tAddr T 0 ∧
    (nsInstructions.foldl execInstrBr st).getReg .x4 = BitVec.ofInt 64 0 ∧
    (nsInstructions.foldl execInstrBr st).getReg .x3 = mask32 ∧
    (∀ a, (nsInstructions.foldl execInstrBr st).getMem a = st.getMem a) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x6 → (nsInstructions.foldl execInstrBr st).getReg reg = st.getReg reg) := by
  simp only [nsInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r10, ext16, reg_zero]
  refine ⟨by bv_omega, ?_, by decide, by decide, fun _ => trivial, ?_⟩
  · unfold tAddr wordAddress; rfl
  · intro reg h3 h4 h6; cases reg <;> simp_all [reg_zero]

theorem run_ns (st : State) (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4508)) :
    Runs Program.image st (nsInstructions.foldl execInstrBr st) 4 4 := by
  apply run_path nsInstructions [4508,4509,4510,4511] st rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [nsInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Normalisation loop (4512..4518) -/

def nlEnd (state : State) : State := tLoopInstructions.foldl execInstrBr state

theorem nl_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4512)) :
    (nlEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 4518) ∧
    (nlEnd state).getReg .x4 = BitVec.sshiftRight (tLoopAcc state) 32 ∧
    (nlEnd state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (∀ address, (nlEnd state).getMem address =
      if address = state.getReg .x6 then tLoopAcc state &&& state.getReg .x3 else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 →
      (nlEnd state).getReg reg = state.getReg reg) := by
  simp only [nlEnd, tLoopInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, tLoopAcc]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h4 h6 h8 h11; cases reg <;> simp_all [reg_zero]

theorem run_nlBody (state : State) (T j : Nat) (hT : T < 288) (hj : j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4512))
    (r6 : state.getReg .x6 = tAddr T j) :
    Runs Program.image state (nlEnd state) 6 6 := by
  have h := run_pathPriced tLoopInstructions [4512,4513,4514,4515,4516,4517] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [tLoopInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
        simp [tLoopInstructions, r6, ext0', tAddr]
      · rfl
      · rfl
      · refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
        simp [tLoopInstructions, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr]
      · rfl
      · rfl)
  exact h

theorem run_nlLoop (T n : ℕ) (hT : T < 288) (hn : n ≤ 256) (W : ℕ → ℤ)
    (hW : ∀ x, -2 ^ 62 ≤ W x ∧ W x ≤ 2 ^ 62) :
    ∀ (count j : ℕ) (state : State), j + count = n → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 4512) → state.getReg .x3 = mask32 →
      state.getReg .x14 = tAddr T n → state.getReg .x6 = tAddr T j →
      state.getReg .x4 = BitVec.ofInt 64 (nc W j).2 →
      (∀ x < j, state.getMem (tAddr T x) = BitVec.ofNat 64 ((nc W j).1 x)) →
      (∀ x, j ≤ x → x < n → state.getMem (tAddr T x) = BitVec.ofInt 64 (W x)) →
      ∃ finish steps, Runs Program.image state finish steps (7 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 4519) ∧
        finish.getReg .x4 = BitVec.ofInt 64 (nc W n).2 ∧
        (∀ x < n, finish.getMem (tAddr T x) = BitVec.ofNat 64 ((nc W n).1 x)) ∧
        (∀ address, (∀ x < n, address ≠ tAddr T x) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ pc r3 rEnd r6 r4 memD memW
    have f1 := nl_fields state pc
    have run1 := run_nlBody state T j hT (by omega) pc r6
    let s1 := nlEnd state
    have regs1 := f1.2.2.2.2
    obtain ⟨_, _, c1, c2⟩ := nc_spec W hW j
    set c := (nc W j).2 with hc
    set a : ℤ := W j + c with ha
    have acc : tLoopAcc state = BitVec.ofInt 64 a := by
      unfold tLoopAcc
      rw [r6, memW j le_rfl (by omega), r4, ha, BitVec.ofInt_add]
    have bounds : -2^63 ≤ a ∧ a < 2^63 := by
      have := hW j; constructor <;> omega
    have step : nc W (j + 1) = (Function.update (nc W j).1 j (a % 4294967296).toNat, a / 4294967296) := rfl
    have newCarry : s1.getReg .x4 = BitVec.ofInt 64 (nc W (j + 1)).2 := by
      rw [f1.2.1, acc, sra_ofInt a bounds.1 bounds.2, step]
    have digit : tLoopAcc state &&& state.getReg .x3 = BitVec.ofNat 64 ((a % 4294967296).toNat) := by
      rw [acc, r3, mask_ofInt]
    have mem1 : ∀ x < j + 1, s1.getMem (tAddr T x) = BitVec.ofNat 64 ((nc W (j + 1)).1 x) := by
      intro x hx
      rw [f1.2.2.2.1, step]
      dsimp only
      by_cases hxj : x = j
      · subst hxj; rw [if_pos r6.symm, digit, Function.update_self]
      · rw [if_neg (by rw [r6]; exact tAddr_ne T x j hT (by omega) (by omega) hxj),
          Function.update_of_ne hxj, memD x (by omega)]
    have frame1 : ∀ address, address ≠ tAddr T j → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.1, r6, if_neg h]
    have memW1 : ∀ x, j + 1 ≤ x → x < n → s1.getMem (tAddr T x) = BitVec.ofInt 64 (W x) := by
      intro x h1 h2
      rw [frame1 _ (tAddr_ne T x j hT (by omega) (by omega) (by omega)), memW x (by omega) h2]
    have x6 : s1.getReg .x6 = tAddr T (j + 1) := by rw [f1.2.2.1, r6, tAddr_succ]
    have keep : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 →
        s1.getReg reg = state.getReg reg := regs1
    have xEnd : s1.getReg .x14 = tAddr T n := by
      rw [keep .x14 (by decide) (by decide) (by decide) (by decide), rEnd]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x6 = s1.getReg .x14 := by
        rw [x6, xEnd, show j + 1 = n by omega]
      have run2 := run_bne_fall s1 4518 .x6 .x14 _ f1.1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, newCarry, show j + 1 = n by omega]
      · intro x hx
        rw [mem_pc, ← show j + 1 = n by omega]
        exact mem1 x (by omega)
      · intro address outside
        rw [mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h6 h8 h11
        rw [reg_pc, keep reg h4 h6 h8 h11]
    · have different : s1.getReg .x6 ≠ s1.getReg .x14 := by
        rw [x6, xEnd]; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 4518 .x6 .x14 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-24)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4512) := by
        show (nlEnd state).pc + signExtend13 (BitVec.ofInt 13 (-24)) = _
        rw [f1.1]; decide
      have k : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 →
          s2.getReg reg = state.getReg reg := by
        intro reg a b c d; rw [reg_pc]; exact keep reg a b c d
      obtain ⟨finish, steps, run3, p3, c3, mem3, frame3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) pc2
        (by rw [k .x3 (by decide) (by decide) (by decide) (by decide), r3])
        (by rw [reg_pc, xEnd]) (by rw [reg_pc, x6]) (by rw [reg_pc, newCarry])
        (by intro x hx; rw [mem_pc, mem1 x hx]) (by intro x h1 h2; rw [mem_pc, memW1 x h1 h2])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 6 + 1 + 7 * count = 7 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, c3, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address outside, mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h6 h8 h11
        rw [regs3 reg h4 h6 h8 h11, k reg h4 h6 h8 h11]


theorem fnd_word (d : ℕ) (h1 : 0 < d) (h2 : d < B) :
    mask32 - BitVec.ofNat 64 d + signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 (B - d) := by
  rw [show signExtend12 (1 : BitVec 12) = 1#64 by decide]
  rw [B_eq] at h2 ⊢
  have hm : mask32.toNat = 4294967295 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, hm, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem cl_word (d : ℕ) (h2 : d < B) :
    mask32 - BitVec.ofNat 64 d = BitVec.ofNat 64 (B - 1 - d) := by
  rw [B_eq] at h2 ⊢
  have hm : mask32.toNat = 4294967295 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, hm, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem top_word (C : ℤ) : BitVec.ofInt 64 C ^^^ signExtend12 (-1 : BitVec 12) = BitVec.ofInt 64 (-C - 1) := by
  rw [show signExtend12 (-1 : BitVec 12) = BitVec.allOnes 64 by decide, BitVec.xor_allOnes]
  rw [show -C - 1 = -C + (-1) by ring, BitVec.ofInt_add, BitVec.ofInt_neg, show BitVec.ofInt 64 (-1) = -1#64 by decide]
  have := BitVec.neg_eq_not_add (BitVec.ofInt 64 C)
  rw [this]; bv_omega

theorem negc_word (C : ℤ) : 0#64 - BitVec.ofInt 64 C = BitVec.ofInt 64 (-C) := by
  rw [BitVec.ofInt_neg, BitVec.zero_sub]

theorem int_word (C : ℤ) (h : 0 ≤ C) : BitVec.ofInt 64 C = BitVec.ofNat 64 C.toNat := by
  rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h]

theorem bm64' (x : ℤ) (h1 : -2^63 ≤ x) (h2 : x < 2^63) : x.bmod (2^64) = x :=
  Int.bmod_eq_of_le_mul_two (by push_cast; omega) (by push_cast; omega)

theorem slt_word (c : ℤ) (h1 : -2^63 ≤ c) (h2 : c < 2^63) :
    BitVec.slt (BitVec.ofInt 64 c) 0#64 = decide (c < 0) := by
  simp only [BitVec.slt, BitVec.toInt_ofInt, bm64' c h1 h2]
  rfl

theorem addr_m8 (T m : ℕ) : tAddr T (m + 1) + signExtend12 (-8 : BitVec 12) = tAddr T m := by
  rw [show signExtend12 (-8 : BitVec 12) = -8#64 by decide]
  unfold tAddr wordAddress
  rw [show (16 + 8 * (m + 1)) = (16 + 8 * m) + 8 by ring, ← BitVec.ofNat_add_ofNat]
  rw [show (BitVec.ofNat 64 8) = 8#64 from rfl]; bv_omega

theorem int_word_zero (v : ℤ) (h1 : 0 ≤ v) (h2 : v < 2^63) : BitVec.ofInt 64 v = 0#64 ↔ v = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rw [BitVec.toInt_ofInt, bm64' v (by omega) h2] at this
    simpa using this
  · intro h; subst h; rfl

theorem alu_fields (st : State) (ins : Instr) (rd : Reg) (v : BitVec 64) (h0 : rd ≠ .x0)
    (hex : execInstrBr st ins = (st.setReg rd v).setPC (st.pc + 4)) :
    (execInstrBr st ins).pc = st.pc + 4 ∧ (execInstrBr st ins).getReg rd = v ∧
    (∀ reg, reg ≠ rd → (execInstrBr st ins).getReg reg = st.getReg reg) ∧
    (∀ a, (execInstrBr st ins).getMem a = st.getMem a) := by
  rw [hex]
  simp only [pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg]
  refine ⟨trivial, ?_, ?_, fun _ => trivial⟩
  · simp [h0]
  · intro reg h; simp [h]; intro e; subst e; rfl

theorem lastNZ_succ (g : ℕ → ℕ) (n : ℕ) : lastNZ g (n + 1) = if g n = 0 then lastNZ g n else n + 1 := rfl

theorem lastNZ_above (g : ℕ → ℕ) (m : ℕ) : ∀ k, (∀ x, m ≤ x → x < m + k → g x = 0) →
    lastNZ g (m + k) = lastNZ g m
  | 0, _ => rfl
  | k + 1, h => by
    rw [show m + (k + 1) = (m + k) + 1 by ring, lastNZ_succ, if_pos (h _ (by omega) (by omega)),
      lastNZ_above g m k (fun x h1 h2 => h x h1 (by omega))]

def TailOut (T Nc : ℕ) (G : ℕ → ℕ) (st fin : State) : Prop :=
  fin.pc = BitVec.ofNat 64 (4096 + 4 * 4555) ∧
  (∀ x ≤ Nc, fin.getMem (tAddr T x) = BitVec.ofNat 64 (G x)) ∧
  fin.getReg .x12 = tAddr T (lastNZ G (Nc + 1)) ∧
  (∀ a, (∀ x ≤ Nc, a ≠ tAddr T x) → fin.getMem a = st.getMem a) ∧
  (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 → fin.getReg reg = st.getReg reg)

theorem tailOut_trans {T Nc : ℕ} {G : ℕ → ℕ} {st st' fin : State}
    (hm : ∀ a, (∀ x ≤ Nc, a ≠ tAddr T x) → st'.getMem a = st.getMem a)
    (hr : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 → st'.getReg reg = st.getReg reg)
    (h : TailOut T Nc G st' fin) : TailOut T Nc G st fin := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, c, fun x hx => (d x hx).trans (hm x hx), fun reg h1 h2 h3 h4 => ?_⟩
  rw [e reg h1 h2 h3 h4, hr reg h1 h2 h3 h4]

/-! ### Backward length scan (4526..4530) -/

theorem run_scan (T Nc : ℕ) (hT : T < 288) (hNc : Nc ≤ 255) (G : ℕ → ℕ) (hG : ∀ x, G x < B) :
    ∀ n (st : State), n + 1 ≤ Nc → st.pc = BitVec.ofNat 64 (4096 + 4 * 4526) →
      st.getReg .x12 = tAddr T (n + 1) → st.getReg .x6 = tAddr T 0 →
      (∀ x ≤ Nc, st.getMem (tAddr T x) = BitVec.ofNat 64 (G x)) →
      (∀ x, n + 1 ≤ x → x ≤ Nc → G x = 0) →
      ∃ fin steps cyc, Runs Program.image st fin steps cyc ∧ cyc ≤ 4 * (n + 1) + 1 ∧
        fin.pc = BitVec.ofNat 64 (4096 + 4 * 4555) ∧
        fin.getReg .x12 = tAddr T (lastNZ G (Nc + 1)) ∧
        (∀ a, fin.getMem a = st.getMem a) ∧
        (∀ reg, reg ≠ .x11 → reg ≠ .x12 → fin.getReg reg = st.getReg reg) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro st hn pc r12 r6 memG zeros
  have run1 := run_ld1 st 4526 .x11 .x12 (-8) T (16 + 8 * n) (by decide) hT (by omega) (by omega) pc rfl
    (by rw [r12, addr_m8]; rfl)
  obtain ⟨p1, x11, g1, m1⟩ := ld_fields st .x11 .x12 (-8) (by decide)
  set s1 := execInstrBr st (.LD .x11 .x12 (-8))
  have p1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * 4527) := by rw [p1, pc, pc_step]
  have x11' : s1.getReg .x11 = BitVec.ofNat 64 (G n) := by
    rw [x11, r12, addr_m8, memG n (by omega)]
  have gn := hG n
  rw [B_eq] at gn
  by_cases hz : G n = 0
  · have same : s1.getReg .x11 = s1.getReg .x0 := by rw [x11', hz]; rfl
    have run2 := run_bne_fall s1 4527 .x11 .x0 _ p1' (by decide) rfl same
    set s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (4527 + 1)))
    have run3 := run_alu1 s2 4528 (.ADDI .x12 .x12 (-8)) (by decide) rfl rfl rfl rfl
    obtain ⟨p3, x12', g3, m3⟩ := addi_fields s2 .x12 .x12 (-8) (by decide)
    set s3 := execInstrBr s2 (.ADDI .x12 .x12 (-8))
    have p3' : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4529) := by rw [p3]; rfl
    have x12n : s3.getReg .x12 = tAddr T n := by
      rw [x12', reg_pc, g1 .x12 (by decide), r12, addr_m8]
    have keep3 : ∀ reg, reg ≠ .x11 → reg ≠ .x12 → s3.getReg reg = st.getReg reg := by
      intro reg a b; rw [g3 reg b, reg_pc, g1 reg a]
    have mem3 : ∀ a, s3.getMem a = st.getMem a := by intro a; rw [m3, mem_pc, m1]
    have x6' : s3.getReg .x6 = tAddr T 0 := by rw [keep3 .x6 (by decide) (by decide), r6]
    rcases n with _ | n'
    · have same' : s3.getReg .x12 = s3.getReg .x6 := by rw [x12n, x6']
      have run4 := run_bne_fall s3 4529 .x12 .x6 _ p3' (by decide) rfl same'
      set s4 := s3.setPC (BitVec.ofNat 64 (4096 + 4 * (4529 + 1)))
      have run5 := AddSubWide.run_jal s4 4530 (BitVec.ofInt 21 100) rfl (by decide) rfl
      refine ⟨_, _, _, (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, by omega, ?_, ?_, ?_, ?_⟩
      · rw [AddSubWide.jal_pc]; rfl
      · rw [AddSubWide.jal_regs, reg_pc, x12n]
        have := lastNZ_above G 0 (Nc + 1) (fun x _ h2 => by
          by_cases hx : x = 0
          · subst hx; exact hz
          · exact zeros x (by omega) (by omega))
        rw [zero_add] at this; rw [this]; rfl
      · intro a; rw [AddSubWide.jal_mem, mem_pc, mem3]
      · intro reg a b; rw [AddSubWide.jal_regs, reg_pc, keep3 reg a b]
    · have diff : s3.getReg .x12 ≠ s3.getReg .x6 := by
        rw [x12n, x6']; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
      have run4 := run_bne_taken s3 4529 .x12 .x6 (BitVec.ofInt 13 (-12)) p3' (by decide) rfl diff
      set s4 := s3.setPC (s3.pc + signExtend13 (BitVec.ofInt 13 (-12)))
      have p4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 4526) := by show s3.pc + _ = _; rw [p3']; decide
      obtain ⟨fin, st5, cy5, run5, c5, p5, x12f, m5, g5⟩ := ih n' (by omega) s4 (by omega) p4
        (by rw [reg_pc, x12n]) (by rw [reg_pc, x6'])
        (by intro x hx; rw [mem_pc, mem3, memG x hx])
        (by intro x h1 h2; by_cases hx : x = n' + 1
            · rw [hx]; exact hz
            · exact zeros x (by omega) h2)
      refine ⟨fin, _, _, ((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5), by omega, p5, x12f,
        ?_, ?_⟩
      · intro a; rw [m5, mem_pc, mem3]
      · intro reg a b; rw [g5 reg a b, reg_pc, keep3 reg a b]
  · have diff : s1.getReg .x11 ≠ s1.getReg .x0 := by
      rw [x11']; intro h; exact hz ((digit_word_zero _ gn).mp h)
    have run2 := run_bne_taken s1 4527 .x11 .x0 (BitVec.ofInt 13 112) p1' (by decide) rfl diff
    refine ⟨_, _, _, run1.thenDo run2, by omega, ?_, ?_, ?_, ?_⟩
    · show s1.pc + _ = _; rw [p1']; decide
    · rw [reg_pc, g1 .x12 (by decide), r12]
      have := lastNZ_above G (n + 1) (Nc - n) (fun x h1 h2 => zeros x h1 (by omega))
      rw [show n + 1 + (Nc - n) = Nc + 1 by omega] at this
      rw [this, lastNZ_succ, if_neg hz]
    · intro a; rw [mem_pc, m1]
    · intro reg a b; rw [reg_pc, g1 reg a]

theorem addr0 (T x : ℕ) : tAddr T x + signExtend12 (0 : BitVec 12) = tAddr T x := by
  rw [ext0, BitVec.add_zero]

theorem addr8 (T x : ℕ) : tAddr T x + signExtend12 (8 : BitVec 12) = tAddr T (x + 1) := by
  rw [ext8, tAddr_succ]

/-! ### Positive tail (4522..4525) -/

theorem run_pos (T Nc : ℕ) (hT : T < 288) (hNc1 : 1 ≤ Nc) (hNc : Nc ≤ 255) (G : ℕ → ℕ) (hG : ∀ x, G x < B)
    (C : ℤ) (hC0 : 0 ≤ C) (hC1 : C < 2 ^ 32) (hTop : G Nc = C.toNat) (st : State)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4522)) (r4 : st.getReg .x4 = BitVec.ofInt 64 C)
    (r14 : st.getReg .x14 = tAddr T Nc) (r6 : st.getReg .x6 = tAddr T 0)
    (memLo : ∀ x < Nc, st.getMem (tAddr T x) = BitVec.ofNat 64 (G x)) :
    ∃ fin steps cyc, Runs Program.image st fin steps cyc ∧ cyc ≤ 4 * Nc + 5 ∧ TailOut T Nc G st fin := by
  have run1 := run_sd1 st 4522 .x14 .x4 0 T (16 + 8 * Nc) (by decide) hT (by omega) (by omega) pc rfl
    (by rw [r14, addr0]; rfl)
  obtain ⟨p1, g1, m1⟩ := sd_fields st .x14 .x4 0
  set s1 := execInstrBr st (.SD .x14 .x4 0)
  have mem1 : ∀ x ≤ Nc, s1.getMem (tAddr T x) = BitVec.ofNat 64 (G x) := by
    intro x hx
    rw [m1, r14, addr0, r4]
    by_cases h : x = Nc
    · subst h; rw [if_pos rfl, hTop, int_word C hC0]
    · rw [if_neg (tAddr_ne T x Nc hT (by omega) (by omega) h), memLo x (by omega)]
  have frame1 : ∀ a, (∀ x ≤ Nc, a ≠ tAddr T x) → s1.getMem a = st.getMem a := by
    intro a h; rw [m1, r14, addr0, if_neg (h Nc le_rfl)]
  have run2 := run_alu1 s1 4523 (.ADDI .x12 .x14 8) (by decide) (by rw [p1, pc, pc_step]) rfl rfl rfl
  obtain ⟨p2, x12', g2, m2⟩ := addi_fields s1 .x12 .x14 8 (by decide)
  set s2 := execInstrBr s1 (.ADDI .x12 .x14 8)
  have p2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4524) := by rw [p2, p1, pc, pc_step, pc_step]
  have keep2 : ∀ reg, reg ≠ .x12 → s2.getReg reg = st.getReg reg := by
    intro reg h; rw [g2 reg h, g1]
  have x4' : s2.getReg .x4 = BitVec.ofInt 64 C := by rw [keep2 .x4 (by decide), r4]
  by_cases hz : C = 0
  · have same : s2.getReg .x4 = s2.getReg .x0 := by rw [x4', hz]; rfl
    have run3 := run_bne_fall s2 4524 .x4 .x0 _ p2' (by decide) rfl same
    set s3 := s2.setPC (BitVec.ofNat 64 (4096 + 4 * (4524 + 1)))
    have run4 := run_alu1 s3 4525 (.ADDI .x12 .x14 0) (by decide) rfl rfl rfl rfl
    obtain ⟨p4, x12'', g4, m4⟩ := addi_fields s3 .x12 .x14 0 (by decide)
    set s4 := execInstrBr s3 (.ADDI .x12 .x14 0)
    have hGN : G Nc = 0 := by rw [hTop, hz]; rfl
    obtain ⟨fin, st5, cy5, run5, c5, p5, x12f, m5, g5⟩ :=
      run_scan T Nc hT hNc G hG (Nc - 1) s4 (by omega) (by rw [p4]; rfl)
        (by rw [x12'', reg_pc, keep2 .x14 (by decide), r14, addr0, show Nc - 1 + 1 = Nc by omega])
        (by rw [g4 .x6 (by decide), reg_pc, keep2 .x6 (by decide), r6])
        (by intro x hx; rw [m4, mem_pc, m2, mem1 x hx])
        (by intro x h1 h2; rw [show x = Nc by omega]; exact hGN)
    refine ⟨fin, _, _, (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, ?_, p5, ?_, x12f, ?_, ?_⟩
    · rw [show Nc - 1 + 1 = Nc by omega] at c5; omega
    · intro x hx; rw [m5, m4, mem_pc, m2, mem1 x hx]
    · intro a h; rw [m5, m4, mem_pc, m2, frame1 a h]
    · intro reg a b c d; rw [g5 reg c d, g4 reg d, reg_pc, keep2 reg d]
  · have diff : s2.getReg .x4 ≠ s2.getReg .x0 := by
      rw [x4']; intro h
      exact hz ((int_word_zero C hC0 (by omega)).mp h)
    have run3 := run_bne_taken s2 4524 .x4 .x0 (BitVec.ofInt 13 124) p2' (by decide) rfl diff
    refine ⟨_, _, _, (run1.thenDo run2).thenDo run3, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · show s2.pc + _ = _; rw [p2']; decide
    · intro x hx; rw [mem_pc, m2, mem1 x hx]
    · rw [reg_pc, x12', g1, r14, addr8, lastNZ_succ, if_neg (by rw [hTop]; omega)]
    · intro a h; rw [mem_pc, m2, frame1 a h]
    · intro reg a b c d; rw [reg_pc, keep2 reg d]

/-! ### Negative tail: top digit (4551..4554) -/

theorem run_top (T Nc : ℕ) (hT : T < 288) (hNc : Nc ≤ 255) (G : ℕ → ℕ)
    (C : ℤ) (hC0 : C < 0) (hC1 : -2 ^ 32 < C) (hTop : G Nc = (-C - 1).toNat) (st : State)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4551)) (r4 : st.getReg .x4 = BitVec.ofInt 64 C)
    (r14 : st.getReg .x14 = tAddr T Nc) (r12 : st.getReg .x12 = tAddr T (lastNZ G Nc))
    (memLo : ∀ x < Nc, st.getMem (tAddr T x) = BitVec.ofNat 64 (G x)) :
    ∃ fin steps cyc, Runs Program.image st fin steps cyc ∧ cyc ≤ 4 ∧ TailOut T Nc G st fin := by
  have run1 := run_alu1 st 4551 (.XORI .x4 .x4 (-1)) (by decide) pc rfl rfl rfl
  obtain ⟨p1, x4', g1, m1⟩ := alu_fields st (.XORI .x4 .x4 (-1)) .x4 _ (by decide) rfl
  set s1 := execInstrBr st (.XORI .x4 .x4 (-1))
  have x4v : s1.getReg .x4 = BitVec.ofInt 64 (-C - 1) := by rw [x4', r4, top_word]
  have run2 := run_sd1 s1 4552 .x14 .x4 0 T (16 + 8 * Nc) (by decide) hT (by omega) (by omega)
    (by rw [p1, pc, pc_step]) rfl (by rw [g1 .x14 (by decide), r14, addr0]; rfl)
  obtain ⟨p2, g2, m2⟩ := sd_fields s1 .x14 .x4 0
  set s2 := execInstrBr s1 (.SD .x14 .x4 0)
  have p2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4553) := by rw [p2, p1, pc, pc_step, pc_step]
  have mem2 : ∀ x ≤ Nc, s2.getMem (tAddr T x) = BitVec.ofNat 64 (G x) := by
    intro x hx
    rw [m2, g1 .x14 (by decide), r14, addr0, m1]
    by_cases h : x = Nc
    · subst h; rw [if_pos rfl, x4v, hTop, int_word _ (by omega)]
    · rw [if_neg (tAddr_ne T x Nc hT (by omega) (by omega) h), memLo x (by omega)]
  have frame2 : ∀ a, (∀ x ≤ Nc, a ≠ tAddr T x) → s2.getMem a = st.getMem a := by
    intro a h; rw [m2, g1 .x14 (by decide), r14, addr0, if_neg (h Nc le_rfl), m1]
  have keep2 : ∀ reg, reg ≠ .x4 → s2.getReg reg = st.getReg reg := by
    intro reg h; rw [g2, g1 reg h]
  have x4'' : s2.getReg .x4 = BitVec.ofInt 64 (-C - 1) := by rw [g2, x4v]
  by_cases hz : -C - 1 = 0
  · have same : s2.getReg .x4 = s2.getReg .x0 := by rw [x4'', hz]; rfl
    have run3 := run_beq_taken s2 4553 .x4 .x0 (BitVec.ofInt 13 8) p2' (by decide) rfl same
    refine ⟨_, _, _, (run1.thenDo run2).thenDo run3, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · show s2.pc + _ = _; rw [p2']; decide
    · intro x hx; rw [mem_pc, mem2 x hx]
    · rw [reg_pc, keep2 .x12 (by decide), r12, lastNZ_succ, if_pos (by rw [hTop, hz]; rfl)]
    · intro a h; rw [mem_pc, frame2 a h]
    · intro reg a b c d; rw [reg_pc, keep2 reg a]
  · have diff : s2.getReg .x4 ≠ s2.getReg .x0 := by
      rw [x4'']; intro h
      exact hz ((int_word_zero _ (by omega) (by omega)).mp h)
    have run3 := run_beq_fall s2 4553 .x4 .x0 _ p2' (by decide) rfl diff
    set s3 := s2.setPC (BitVec.ofNat 64 (4096 + 4 * (4553 + 1)))
    have run4 := run_alu1 s3 4554 (.ADDI .x12 .x14 8) (by decide) rfl rfl rfl rfl
    obtain ⟨p4, x12', g4, m4⟩ := addi_fields s3 .x12 .x14 8 (by decide)
    refine ⟨_, _, _, ((run1.thenDo run2).thenDo run3).thenDo run4, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [p4]; rfl
    · intro x hx; rw [m4, mem_pc, mem2 x hx]
    · rw [x12', reg_pc, keep2 .x14 (by decide), r14, addr8, lastNZ_succ, if_neg (by rw [hTop]; omega)]
    · intro a h; rw [m4, mem_pc, frame2 a h]
    · intro reg a b c d; rw [g4 reg d, reg_pc, keep2 reg a]

/-! ### Negative tail: complement loop (4544..4550) -/

theorem run_cl (T Nc : ℕ) (hT : T < 288) (hNc : Nc ≤ 255) (G D : ℕ → ℕ) (hD : ∀ x, D x < B) (f : ℕ)
    (hGcl : ∀ x, f < x → x < Nc → G x = B - 1 - D x)
    (C : ℤ) (hC0 : C < 0) (hC1 : -2 ^ 32 < C) (hTop : G Nc = (-C - 1).toNat) :
    ∀ cnt j (st : State), j + cnt = Nc → 0 < cnt → f < j →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 4544) → st.getReg .x6 = tAddr T j →
      st.getReg .x14 = tAddr T Nc → st.getReg .x3 = mask32 → st.getReg .x4 = BitVec.ofInt 64 C →
      st.getReg .x12 = tAddr T (lastNZ G j) →
      (∀ x < j, st.getMem (tAddr T x) = BitVec.ofNat 64 (G x)) →
      (∀ x, j ≤ x → x < Nc → st.getMem (tAddr T x) = BitVec.ofNat 64 (D x)) →
      ∃ fin steps cyc, Runs Program.image st fin steps cyc ∧ cyc ≤ 7 * cnt + 4 ∧ TailOut T Nc G st fin := by
  intro cnt
  induction cnt with
  | zero => intro j st h h0; omega
  | succ cnt ih =>
  intro j st total _ hfj pc r6 r14 r3 r4 r12 memG memD
  have run1 := run_ld1 st 4544 .x11 .x6 0 T (16 + 8 * j) (by decide) hT (by omega) (by omega) pc rfl
    (by rw [r6, addr0]; rfl)
  obtain ⟨p1, x11, g1, m1⟩ := ld_fields st .x11 .x6 0 (by decide)
  set s1 := execInstrBr st (.LD .x11 .x6 0)
  have run2 := run_alu1 s1 4545 (.SUB .x11 .x3 .x11) (by decide) (by rw [p1, pc, pc_step]) rfl rfl rfl
  obtain ⟨p2, x11b, g2, m2⟩ := alu_fields s1 (.SUB .x11 .x3 .x11) .x11 _ (by decide) rfl
  set s2 := execInstrBr s1 (.SUB .x11 .x3 .x11)
  have dj := hD j
  have gj : G j = B - 1 - D j := hGcl j hfj (by omega)
  have x11v : s2.getReg .x11 = BitVec.ofNat 64 (G j) := by
    rw [x11b, g1 .x3 (by decide), r3, x11, r6, addr0, memD j le_rfl (by omega), gj, cl_word _ dj]
  have run3 := run_sd1 s2 4546 .x6 .x11 0 T (16 + 8 * j) (by decide) hT (by omega) (by omega)
    (by rw [p2, p1, pc, pc_step, pc_step]) rfl (by rw [g2 .x6 (by decide), g1 .x6 (by decide), r6, addr0]; rfl)
  obtain ⟨p3, g3, m3⟩ := sd_fields s2 .x6 .x11 0
  set s3 := execInstrBr s2 (.SD .x6 .x11 0)
  have run4 := run_alu1 s3 4547 (.ADDI .x6 .x6 8) (by decide) (by rw [p3, p2, p1, pc, pc_step, pc_step, pc_step])
    rfl rfl rfl
  obtain ⟨p4, x6', g4, m4⟩ := addi_fields s3 .x6 .x6 8 (by decide)
  set s4 := execInstrBr s3 (.ADDI .x6 .x6 8)
  have p4' : s4.pc = BitVec.ofNat 64 (4096 + 4 * 4548) := by rw [p4, p3, p2, p1, pc, pc_step, pc_step, pc_step, pc_step]
  have x6v : s4.getReg .x6 = tAddr T (j + 1) := by
    rw [x6', g3, g2 .x6 (by decide), g1 .x6 (by decide), r6, addr8]
  have keep4 : ∀ reg, reg ≠ .x6 → reg ≠ .x11 → s4.getReg reg = st.getReg reg := by
    intro reg a b; rw [g4 reg a, g3, g2 reg b, g1 reg b]
  have mem4 : ∀ a, s4.getMem a = if a = tAddr T j then BitVec.ofNat 64 (G j) else st.getMem a := by
    intro a; rw [m4, m3, g2 .x6 (by decide), g1 .x6 (by decide), r6, addr0, x11v, m2, m1]
  have x11c : s4.getReg .x11 = BitVec.ofNat 64 (G j) := by rw [g4 .x11 (by decide), g3, x11v]
  have gjb : G j < 2 ^ 32 := by rw [gj, B_eq] at *; omega
  -- the tracking branch
  have mid : ∃ s5 st5 cy5, Runs Program.image s4 s5 st5 cy5 ∧ cy5 ≤ 2 ∧
      s5.pc = BitVec.ofNat 64 (4096 + 4 * 4550) ∧ s5.getReg .x12 = tAddr T (lastNZ G (j + 1)) ∧
      (∀ a, s5.getMem a = s4.getMem a) ∧ (∀ reg, reg ≠ .x12 → s5.getReg reg = s4.getReg reg) := by
    by_cases hz : G j = 0
    · have same : s4.getReg .x11 = s4.getReg .x0 := by rw [x11c, hz]; rfl
      have r := run_beq_taken s4 4548 .x11 .x0 (BitVec.ofInt 13 8) p4' (by decide) rfl same
      refine ⟨_, _, _, r, by omega, ?_, ?_, fun a => mem_pc _ _ a, fun reg _ => reg_pc _ _ reg⟩
      · show s4.pc + _ = _; rw [p4']; decide
      · rw [reg_pc, keep4 .x12 (by decide) (by decide), r12, lastNZ_succ, if_pos hz]
    · have diff : s4.getReg .x11 ≠ s4.getReg .x0 := by
        rw [x11c]; intro h; exact hz ((digit_word_zero _ gjb).mp h)
      have r := run_beq_fall s4 4548 .x11 .x0 _ p4' (by decide) rfl diff
      set s4a := s4.setPC (BitVec.ofNat 64 (4096 + 4 * (4548 + 1)))
      have ra := run_alu1 s4a 4549 (.ADDI .x12 .x6 0) (by decide) rfl rfl rfl rfl
      obtain ⟨pa, x12a, ga, ma⟩ := addi_fields s4a .x12 .x6 0 (by decide)
      refine ⟨_, _, _, r.thenDo ra, by omega, ?_, ?_, ?_, ?_⟩
      · rw [pa]; rfl
      · rw [x12a, reg_pc, x6v, addr0, lastNZ_succ, if_neg hz]
      · intro a; rw [ma, mem_pc]
      · intro reg h; rw [ga reg h, reg_pc]
  obtain ⟨s5, st5, cy5, run5, c5, p5, x12v, m5, g5⟩ := mid
  have keep5 : ∀ reg, reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 → s5.getReg reg = st.getReg reg := by
    intro reg a b c; rw [g5 reg c, keep4 reg a b]
  have x6_5 : s5.getReg .x6 = tAddr T (j + 1) := by rw [g5 .x6 (by decide), x6v]
  have x14_5 : s5.getReg .x14 = tAddr T Nc := by rw [keep5 .x14 (by decide) (by decide) (by decide), r14]
  have memG5 : ∀ x < j + 1, s5.getMem (tAddr T x) = BitVec.ofNat 64 (G x) := by
    intro x hx; rw [m5, mem4]
    by_cases h : x = j
    · subst h; rw [if_pos rfl]
    · rw [if_neg (tAddr_ne T x j hT (by omega) (by omega) h), memG x (by omega)]
  have frame5 : ∀ a, a ≠ tAddr T j → s5.getMem a = st.getMem a := by
    intro a h; rw [m5, mem4, if_neg h]
  have frameT : ∀ a, (∀ x ≤ Nc, a ≠ tAddr T x) → s5.getMem a = st.getMem a :=
    fun a h => frame5 a (h j (by omega))
  have regT : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 → s5.getReg reg = st.getReg reg :=
    fun reg _ b c d => keep5 reg b c d
  by_cases last : cnt = 0
  · subst last
    have same : s5.getReg .x6 = s5.getReg .x14 := by rw [x6_5, x14_5, show j + 1 = Nc by omega]
    have run6 := run_bne_fall s5 4550 .x6 .x14 _ p5 (by decide) rfl same
    set s6 := s5.setPC (BitVec.ofNat 64 (4096 + 4 * (4550 + 1)))
    obtain ⟨fin, st7, cy7, run7, c7, out⟩ := run_top T Nc hT hNc G C hC0 hC1 hTop s6 rfl
      (by rw [reg_pc, keep5 .x4 (by decide) (by decide) (by decide), r4]) (by rw [reg_pc, x14_5])
      (by rw [reg_pc, x12v, show j + 1 = Nc by omega])
      (by intro x hx; rw [mem_pc, memG5 x (by omega)])
    refine ⟨fin, _, _, (((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo run7,
      by omega, tailOut_trans (fun a h => by rw [mem_pc, frameT a h]) (fun reg a b c d => by
        rw [reg_pc, regT reg a b c d]) out⟩
  · have diff : s5.getReg .x6 ≠ s5.getReg .x14 := by
      rw [x6_5, x14_5]; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
    have run6 := run_bne_taken s5 4550 .x6 .x14 (BitVec.ofInt 13 (-24)) p5 (by decide) rfl diff
    set s6 := s5.setPC (s5.pc + signExtend13 (BitVec.ofInt 13 (-24)))
    have p6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * 4544) := by show s5.pc + _ = _; rw [p5]; decide
    obtain ⟨fin, st7, cy7, run7, c7, out⟩ := ih (j + 1) s6 (by omega) (by omega) (by omega) p6
      (by rw [reg_pc, x6_5]) (by rw [reg_pc, x14_5])
      (by rw [reg_pc, keep5 .x3 (by decide) (by decide) (by decide), r3])
      (by rw [reg_pc, keep5 .x4 (by decide) (by decide) (by decide), r4])
      (by rw [reg_pc, x12v])
      (by intro x hx; rw [mem_pc, memG5 x hx])
      (by intro x h1 h2; rw [mem_pc, frame5 _ (tAddr_ne T x j hT (by omega) (by omega) (by omega)),
            memD x (by omega) h2])
    refine ⟨fin, _, _, (((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo run7,
      by omega, tailOut_trans (fun a h => by rw [mem_pc, frameT a h]) (fun reg a b c d => by
        rw [reg_pc, regT reg a b c d]) out⟩

/-! ### Negative tail: first nonzero digit (4539..4543) -/

theorem run_fnd (T Nc : ℕ) (hT : T < 288) (hNc : Nc ≤ 255) (G D : ℕ → ℕ) (hD : ∀ x, D x < B) (f : ℕ)
    (hf : f < Nc) (hDf : D f ≠ 0) (hz : ∀ x < f, D x = 0) (hGz : ∀ x < f, G x = 0) (hGf : G f = B - D f)
    (hGcl : ∀ x, f < x → x < Nc → G x = B - 1 - D x)
    (C : ℤ) (hC0 : C < 0) (hC1 : -2 ^ 32 < C) (hTop : G Nc = (-C - 1).toNat) (st : State)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4539)) (r6 : st.getReg .x6 = tAddr T (f + 1))
    (r11 : st.getReg .x11 = BitVec.ofNat 64 (D f))
    (r14 : st.getReg .x14 = tAddr T Nc) (r3 : st.getReg .x3 = mask32) (r4 : st.getReg .x4 = BitVec.ofInt 64 C)
    (memD : ∀ x < Nc, st.getMem (tAddr T x) = BitVec.ofNat 64 (D x)) :
    ∃ fin steps cyc, Runs Program.image st fin steps cyc ∧ cyc ≤ 7 * (Nc - f - 1) + 9 ∧
      TailOut T Nc G st fin := by
  have run1 := run_alu1 st 4539 (.SUB .x11 .x3 .x11) (by decide) pc rfl rfl rfl
  obtain ⟨p1, x11a, g1, m1⟩ := alu_fields st (.SUB .x11 .x3 .x11) .x11 _ (by decide) rfl
  set s1 := execInstrBr st (.SUB .x11 .x3 .x11)
  have run2 := run_alu1 s1 4540 (.ADDI .x11 .x11 1) (by decide) (by rw [p1, pc, pc_step]) rfl rfl rfl
  obtain ⟨p2, x11b, g2, m2⟩ := alu_fields s1 (.ADDI .x11 .x11 1) .x11 _ (by decide) rfl
  set s2 := execInstrBr s1 (.ADDI .x11 .x11 1)
  have x11v : s2.getReg .x11 = BitVec.ofNat 64 (G f) := by
    rw [x11b, x11a, r3, r11, hGf, fnd_word _ (by omega) (hD f)]
  have run3 := run_sd1 s2 4541 .x6 .x11 (-8) T (16 + 8 * f) (by decide) hT (by omega) (by omega)
    (by rw [p2, p1, pc, pc_step, pc_step]) rfl
    (by rw [g2 .x6 (by decide), g1 .x6 (by decide), r6, addr_m8]; rfl)
  obtain ⟨p3, g3, m3⟩ := sd_fields s2 .x6 .x11 (-8)
  set s3 := execInstrBr s2 (.SD .x6 .x11 (-8))
  have run4 := run_alu1 s3 4542 (.ADDI .x12 .x6 0) (by decide) (by rw [p3, p2, p1, pc, pc_step, pc_step, pc_step])
    rfl rfl rfl
  obtain ⟨p4, x12', g4, m4⟩ := addi_fields s3 .x12 .x6 0 (by decide)
  set s4 := execInstrBr s3 (.ADDI .x12 .x6 0)
  have p4' : s4.pc = BitVec.ofNat 64 (4096 + 4 * 4543) := by
    rw [p4, p3, p2, p1, pc, pc_step, pc_step, pc_step, pc_step]
  have keep4 : ∀ reg, reg ≠ .x11 → reg ≠ .x12 → s4.getReg reg = st.getReg reg := by
    intro reg a b; rw [g4 reg b, g3, g2 reg a, g1 reg a]
  have mem4 : ∀ a, s4.getMem a = if a = tAddr T f then BitVec.ofNat 64 (G f) else st.getMem a := by
    intro a; rw [m4, m3, g2 .x6 (by decide), g1 .x6 (by decide), r6, addr_m8, x11v, m2, m1]
  have df := hD f
  rw [B_eq] at df
  have gfnz : G f ≠ 0 := by rw [hGf, B_eq]; omega
  have x12v : s4.getReg .x12 = tAddr T (lastNZ G (f + 1)) := by
    rw [x12', g3, g2 .x6 (by decide), g1 .x6 (by decide), r6, addr0, lastNZ_succ, if_neg gfnz]
  have x6v : s4.getReg .x6 = tAddr T (f + 1) := by rw [keep4 .x6 (by decide) (by decide), r6]
  have x14v : s4.getReg .x14 = tAddr T Nc := by rw [keep4 .x14 (by decide) (by decide), r14]
  have memG4 : ∀ x < f + 1, s4.getMem (tAddr T x) = BitVec.ofNat 64 (G x) := by
    intro x hx; rw [mem4]
    by_cases h : x = f
    · subst h; rw [if_pos rfl]
    · rw [if_neg (tAddr_ne T x f hT (by omega) (by omega) h), memD x (by omega), hz x (by omega),
        hGz x (by omega)]
  have frame4 : ∀ a, a ≠ tAddr T f → s4.getMem a = st.getMem a := by
    intro a h; rw [mem4, if_neg h]
  have frameT : ∀ a, (∀ x ≤ Nc, a ≠ tAddr T x) → s4.getMem a = st.getMem a :=
    fun a h => frame4 a (h f (by omega))
  have regT : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 → s4.getReg reg = st.getReg reg :=
    fun reg _ _ c d => keep4 reg c d
  by_cases last : f + 1 = Nc
  · have same : s4.getReg .x6 = s4.getReg .x14 := by rw [x6v, x14v, last]
    have run5 := run_beq_taken s4 4543 .x6 .x14 (BitVec.ofInt 13 32) p4' (by decide) rfl same
    set s5 := s4.setPC (s4.pc + signExtend13 (BitVec.ofInt 13 32))
    have p5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 4551) := by show s4.pc + _ = _; rw [p4']; decide
    obtain ⟨fin, st6, cy6, run6, c6, out⟩ := run_top T Nc hT hNc G C hC0 hC1 hTop s5 p5
      (by rw [reg_pc, keep4 .x4 (by decide) (by decide), r4]) (by rw [reg_pc, x14v])
      (by rw [reg_pc, x12v, last])
      (by intro x hx; rw [mem_pc, memG4 x (by omega)])
    refine ⟨fin, _, _, ((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6,
      by omega, tailOut_trans (fun a h => by rw [mem_pc, frameT a h]) (fun reg a b c d => by
        rw [reg_pc, regT reg a b c d]) out⟩
  · have diff : s4.getReg .x6 ≠ s4.getReg .x14 := by
      rw [x6v, x14v]; exact tAddr_ne T _ _ hT (by omega) (by omega) last
    have run5 := run_beq_fall s4 4543 .x6 .x14 _ p4' (by decide) rfl diff
    set s5 := s4.setPC (BitVec.ofNat 64 (4096 + 4 * (4543 + 1)))
    obtain ⟨fin, st6, cy6, run6, c6, out⟩ := run_cl T Nc hT hNc G D hD f hGcl C hC0 hC1 hTop
      (Nc - (f + 1)) (f + 1) s5 (by omega) (by omega) (by omega) rfl
      (by rw [reg_pc, x6v]) (by rw [reg_pc, x14v])
      (by rw [reg_pc, keep4 .x3 (by decide) (by decide), r3])
      (by rw [reg_pc, keep4 .x4 (by decide) (by decide), r4])
      (by rw [reg_pc, x12v])
      (by intro x hx; rw [mem_pc, memG4 x hx])
      (by intro x h1 h2; rw [mem_pc, frame4 _ (tAddr_ne T x f hT (by omega) (by omega) (by omega)),
            memD x h2])
    refine ⟨fin, _, _, ((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6,
      by omega, tailOut_trans (fun a h => by rw [mem_pc, frameT a h]) (fun reg a b c d => by
        rw [reg_pc, regT reg a b c d]) out⟩

/-! ### Negative tail: zero scan (4531..4538) -/

theorem run_zs (T Nc : ℕ) (hT : T < 288) (hNc : Nc ≤ 255) (G D : ℕ → ℕ) (hD : ∀ x, D x < B)
    (C : ℤ) (hC0 : C < 0) (hC1 : -2 ^ 32 < C)
    (hAll : (∀ x < Nc, D x = 0) → (∀ x < Nc, G x = 0) ∧ G Nc = (-C).toNat)
    (hFound : ∀ f, f < Nc → (∀ x < f, D x = 0) → D f ≠ 0 →
      (∀ x < f, G x = 0) ∧ G f = B - D f ∧ (∀ x, f < x → x < Nc → G x = B - 1 - D x) ∧
        G Nc = (-C - 1).toNat) :
    ∀ cnt j (st : State), j + cnt = Nc → 0 < cnt → (∀ x < j, D x = 0) →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 4531) → st.getReg .x6 = tAddr T j →
      st.getReg .x14 = tAddr T Nc → st.getReg .x3 = mask32 → st.getReg .x4 = BitVec.ofInt 64 C →
      (∀ x < Nc, st.getMem (tAddr T x) = BitVec.ofNat 64 (D x)) →
      ∃ fin steps cyc, Runs Program.image st fin steps cyc ∧ cyc ≤ 7 * cnt + 12 ∧ TailOut T Nc G st fin := by
  intro cnt
  induction cnt with
  | zero => intro j st h h0; omega
  | succ cnt ih =>
  intro j st total _ zj pc r6 r14 r3 r4 memD
  have run1 := run_ld1 st 4531 .x11 .x6 0 T (16 + 8 * j) (by decide) hT (by omega) (by omega) pc rfl
    (by rw [r6, addr0]; rfl)
  obtain ⟨p1, x11, g1, m1⟩ := ld_fields st .x11 .x6 0 (by decide)
  set s1 := execInstrBr st (.LD .x11 .x6 0)
  have run2 := run_alu1 s1 4532 (.ADDI .x6 .x6 8) (by decide) (by rw [p1, pc, pc_step]) rfl rfl rfl
  obtain ⟨p2, x6', g2, m2⟩ := addi_fields s1 .x6 .x6 8 (by decide)
  set s2 := execInstrBr s1 (.ADDI .x6 .x6 8)
  have p2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4533) := by rw [p2, p1, pc, pc_step, pc_step]
  have x6v : s2.getReg .x6 = tAddr T (j + 1) := by rw [x6', g1 .x6 (by decide), r6, addr8]
  have x11v : s2.getReg .x11 = BitVec.ofNat 64 (D j) := by
    rw [g2 .x11 (by decide), x11, r6, addr0, memD j (by omega)]
  have keep2 : ∀ reg, reg ≠ .x6 → reg ≠ .x11 → s2.getReg reg = st.getReg reg := by
    intro reg a b; rw [g2 reg a, g1 reg b]
  have mem2 : ∀ a, s2.getMem a = st.getMem a := by intro a; rw [m2, m1]
  have dj := hD j
  rw [B_eq] at dj
  by_cases hDj : D j = 0
  · have same : s2.getReg .x11 = s2.getReg .x0 := by rw [x11v, hDj]; rfl
    have run3 := run_bne_fall s2 4533 .x11 .x0 _ p2' (by decide) rfl same
    set s3 := s2.setPC (BitVec.ofNat 64 (4096 + 4 * (4533 + 1)))
    have x14v : s3.getReg .x14 = tAddr T Nc := by rw [reg_pc, keep2 .x14 (by decide) (by decide), r14]
    have frameT : ∀ a, s3.getMem a = st.getMem a := by intro a; rw [mem_pc, mem2]
    have regT : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 → s3.getReg reg = st.getReg reg :=
      fun reg _ b c _ => by rw [reg_pc, keep2 reg b c]
    by_cases last : cnt = 0
    · subst last
      have same' : s3.getReg .x6 = s3.getReg .x14 := by rw [reg_pc, x6v, x14v, show j + 1 = Nc by omega]
      have run4 := run_bne_fall s3 4534 .x6 .x14 _ rfl (by decide) rfl same'
      set s4 := s3.setPC (BitVec.ofNat 64 (4096 + 4 * (4534 + 1)))
      have allz : ∀ x < Nc, D x = 0 := by
        intro x hx; by_cases h : x = j
        · rw [h]; exact hDj
        · exact zj x (by omega)
      obtain ⟨gz, gtop⟩ := hAll allz
      have run5 := run_alu1 s4 4535 (.SUB .x4 .x0 .x4) (by decide) rfl rfl rfl rfl
      obtain ⟨p5, x4a, g5, m5⟩ := alu_fields s4 (.SUB .x4 .x0 .x4) .x4 _ (by decide) rfl
      set s5 := execInstrBr s4 (.SUB .x4 .x0 .x4)
      have x4v : s5.getReg .x4 = BitVec.ofInt 64 (-C) := by
        rw [x4a, show s4.getReg .x0 = 0#64 from rfl, reg_pc, reg_pc, keep2 .x4 (by decide) (by decide), r4,
          negc_word]
      have x14_5 : s5.getReg .x14 = tAddr T Nc := by rw [g5 .x14 (by decide), reg_pc, x14v]
      have run6 := run_sd1 s5 4536 .x14 .x4 0 T (16 + 8 * Nc) (by decide) hT (by omega) (by omega)
        (by rw [p5]; rfl) rfl (by rw [x14_5, addr0]; rfl)
      obtain ⟨p6, g6, m6⟩ := sd_fields s5 .x14 .x4 0
      set s6 := execInstrBr s5 (.SD .x14 .x4 0)
      have run7 := run_alu1 s6 4537 (.ADDI .x12 .x14 8) (by decide) (by rw [p6, p5]; rfl) rfl rfl rfl
      obtain ⟨p7, x12a, g7, m7⟩ := addi_fields s6 .x12 .x14 8 (by decide)
      set s7 := execInstrBr s6 (.ADDI .x12 .x14 8)
      have run8 := AddSubWide.run_jal s7 4538 (BitVec.ofInt 21 68) (by rw [p7, p6, p5]; rfl) (by decide) rfl
      refine ⟨_, _, _, ((((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo
        run7).thenDo run8, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [AddSubWide.jal_pc, p7, p6, p5]; rfl
      · intro x hx
        rw [AddSubWide.jal_mem, m7, m6, x14_5, addr0]
        by_cases h : x = Nc
        · subst h; rw [if_pos rfl, x4v, gtop, int_word _ (by omega)]
        · rw [if_neg (tAddr_ne T x Nc hT (by omega) (by omega) h), m5, mem_pc, mem_pc, mem2,
            memD x (by omega), allz x (by omega), gz x (by omega)]
      · rw [AddSubWide.jal_regs, x12a, g6, x14_5, addr8, lastNZ_succ, if_neg (by rw [gtop]; omega)]
      · intro a h
        rw [AddSubWide.jal_mem, m7, m6, x14_5, addr0, if_neg (h Nc le_rfl), m5, mem_pc, mem_pc, mem2]
      · intro reg a b c d
        rw [AddSubWide.jal_regs, g7 reg d, g6, g5 reg a, reg_pc, reg_pc, keep2 reg b c]
    · have diff : s3.getReg .x6 ≠ s3.getReg .x14 := by
        rw [reg_pc, x6v, x14v]; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
      have run4 := run_bne_taken s3 4534 .x6 .x14 (BitVec.ofInt 13 (-12)) rfl (by decide) rfl diff
      set s4 := s3.setPC (s3.pc + signExtend13 (BitVec.ofInt 13 (-12)))
      have p4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 4531) := by
        show s3.pc + _ = _; rw [show s3.pc = BitVec.ofNat 64 (4096 + 4 * (4533 + 1)) from rfl]; decide
      obtain ⟨fin, st5, cy5, run5, c5, out⟩ := ih (j + 1) s4 (by omega) (by omega)
        (by intro x hx; by_cases h : x = j
            · rw [h]; exact hDj
            · exact zj x (by omega))
        p4 (by rw [reg_pc, reg_pc, x6v]) (by rw [reg_pc, x14v])
        (by rw [reg_pc, reg_pc, keep2 .x3 (by decide) (by decide), r3])
        (by rw [reg_pc, reg_pc, keep2 .x4 (by decide) (by decide), r4])
        (by intro x hx; rw [mem_pc, frameT, memD x hx])
      refine ⟨fin, _, _, (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, by omega,
        tailOut_trans (fun a _ => by rw [mem_pc, frameT a]) (fun reg a b c d => by
          rw [reg_pc, regT reg a b c d]) out⟩
  · have diff : s2.getReg .x11 ≠ s2.getReg .x0 := by
      rw [x11v]; intro h; exact hDj ((digit_word_zero _ dj).mp h)
    have run3 := run_bne_taken s2 4533 .x11 .x0 (BitVec.ofInt 13 24) p2' (by decide) rfl diff
    set s3 := s2.setPC (s2.pc + signExtend13 (BitVec.ofInt 13 24))
    have p3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4539) := by show s2.pc + _ = _; rw [p2']; decide
    obtain ⟨gz, gf, gcl, gtop⟩ := hFound j (by omega) zj hDj
    obtain ⟨fin, st4, cy4, run4, c4, out⟩ := run_fnd T Nc hT hNc G D hD j (by omega) hDj zj gz gf gcl
      C hC0 hC1 gtop s3 p3 (by rw [reg_pc, x6v]) (by rw [reg_pc, x11v])
      (by rw [reg_pc, keep2 .x14 (by decide) (by decide), r14])
      (by rw [reg_pc, keep2 .x3 (by decide) (by decide), r3])
      (by rw [reg_pc, keep2 .x4 (by decide) (by decide), r4])
      (by intro x hx; rw [mem_pc, mem2, memD x hx])
    refine ⟨fin, _, _, ((run1.thenDo run2).thenDo run3).thenDo run4, by omega,
      tailOut_trans (fun a _ => by rw [mem_pc, mem2]) (fun reg a b c d => by
        rw [reg_pc, keep2 reg b c]) out⟩

/-! ### Length and sign (4555..4562) and return (4563) -/

def lzLenInstructions : List Instr :=
  [.ADDI .x6 .x10 16, .SUB .x13 .x12 .x6, .SRLI .x13 .x13 3, .SD .x10 .x13 8, .XOR .x5 .x5 .x15,
   .SLTU .x13 .x0 .x13, .AND .x5 .x5 .x13, .SD .x10 .x5 0]
def lzLenEnd (state : State) : State := lzLenInstructions.foldl execInstrBr state

theorem lzLen_fields (state : State) (T L : Nat) (sigma b : Bool) (hL : L ≤ 400)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4555))
    (r10 : state.getReg .x10 = workSlot T) (r12 : state.getReg .x12 = tAddr T L)
    (r5 : state.getReg .x5 = bitWord sigma) (r15 : state.getReg .x15 = bitWord b) :
    (lzLenEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 4563) ∧
    (∀ address, (lzLenEnd state).getMem address =
      if address = workSlot T then bitWord ((sigma ^^ b) && decide (L ≠ 0))
      else if address = workSlot T + 8#64 then BitVec.ofNat 64 L else state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x13 → (lzLenEnd state).getReg reg = state.getReg reg) := by
  have z : workSlot T + signExtend12 16 = tAddr T 0 := by unfold tAddr wordAddress; rfl
  simp only [lzLenEnd, lzLenInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, r10, r12, r5, r15, z,
    len_word T L hL, nonzero_bit L hL, bit_logic]
  refine ⟨?_, ?_, ?_⟩
  · bv_omega
  · intro address
    by_cases h0 : address = workSlot T
    · simp [h0]
    · simp [h0]
  · intro reg h5 h6 h13; cases reg <;> simp_all [reg_zero]

theorem run_lzLen (state : State) (T : Nat) (hT : T < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4555)) (r10 : state.getReg .x10 = workSlot T) :
    Runs Program.image state (lzLenEnd state) 8 8 := by
  apply run_path lzLenInstructions [4555,4556,4557,4558,4559,4560,4561,4562] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [lzLenInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    · rfl
    · rfl
    · rfl
    · refine store_valid _ _ _ _ T 8 hT (by decide) (by decide) ?_
      simp [lzLenInstructions, execInstrBr, reg_pc, reg_set, r10, ext8', wordAddress]
    · rfl
    · rfl
    · rfl
    · refine store_valid _ _ _ _ T 0 hT (by decide) (by decide) ?_
      simp [lzLenInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext0', wordAddress]
  · intro i; fin_cases i <;> rfl

/-! ### Dispatch (4519..4521) -/

def dpInstructions : List Instr := [.SLT .x15 .x4 .x0, .ADDI .x6 .x10 16]

theorem dp_fields (state : State) (T : Nat) (C : ℤ) (h1 : -2^63 ≤ C) (h2 : C < 2^63)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4519))
    (r4 : state.getReg .x4 = BitVec.ofInt 64 C) (r10 : state.getReg .x10 = workSlot T) :
    (dpInstructions.foldl execInstrBr state).pc = BitVec.ofNat 64 (4096 + 4 * 4521) ∧
    (dpInstructions.foldl execInstrBr state).getReg .x15 = bitWord (decide (C < 0)) ∧
    (dpInstructions.foldl execInstrBr state).getReg .x6 = tAddr T 0 ∧
    (∀ a, (dpInstructions.foldl execInstrBr state).getMem a = state.getMem a) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x15 → (dpInstructions.foldl execInstrBr state).getReg reg = state.getReg reg) := by
  simp only [dpInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r4, r10, ext16, reg_zero,
    slt_word C h1 h2]
  refine ⟨by bv_omega, ?_, ?_, fun _ => trivial, ?_⟩
  · unfold bitWord; by_cases h : C < 0 <;> simp [h]
  · unfold tAddr wordAddress; rfl
  · intro reg h6 h15; cases reg <;> simp_all [reg_zero]

theorem run_dp (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4519)) :
    Runs Program.image state (dpInstructions.foldl execInstrBr state) 2 2 := by
  apply run_path dpInstructions [4519,4520] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [dpInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Facts about the final digits -/

theorem tail_lo (D : ℕ → ℕ) (C : ℤ) (n x : ℕ) (hx : x < n) :
    tailDigits D C n x = (p2 D (decide (C < 0)) n).1 x := by
  unfold tailDigits; rw [Function.update_of_ne (by omega)]

theorem tail_hi (D : ℕ → ℕ) (C : ℤ) (n : ℕ) :
    tailDigits D C n n = (|C| + (p2 D (decide (C < 0)) n).2).toNat := by
  unfold tailDigits; rw [Function.update_self]

/-! ### The whole tail: 4508 → 2194 -/

theorem run_tail (T Nc : ℕ) (hT : T < 288) (hNc1 : 1 ≤ Nc) (hNc : Nc ≤ 255) (W : ℕ → ℤ)
    (hW : ∀ x, -2 ^ 62 ≤ W x ∧ W x ≤ 2 ^ 62) (σ : Bool) (D G : ℕ → ℕ) (C : ℤ)
    (hD : D = (nc W Nc).1) (hC : C = (nc W Nc).2) (hG : G = tailDigits D C Nc) (st : State)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4508)) (r10 : st.getReg .x10 = workSlot T)
    (r14 : st.getReg .x14 = tAddr T Nc) (r5 : st.getReg .x5 = bitWord σ)
    (memW : ∀ x < Nc, st.getMem (tAddr T x) = BitVec.ofInt 64 (W x)) :
    ∃ fin steps cyc, Runs Program.image st fin steps cyc ∧ cyc ≤ 14 * Nc + 28 ∧
      fin.pc = BitVec.ofNat 64 (4096 + 4 * 2194) ∧
      (∀ x ≤ Nc, fin.getMem (tAddr T x) = BitVec.ofNat 64 (G x)) ∧
      fin.getMem (workSlot T) = bitWord ((σ ^^ decide (C < 0)) && decide (lastNZ G (Nc + 1) ≠ 0)) ∧
      fin.getMem (workSlot T + 8#64) = BitVec.ofNat 64 (lastNZ G (Nc + 1)) ∧
      (∀ a, (∀ x ≤ Nc, a ≠ tAddr T x) → a ≠ workSlot T → a ≠ workSlot T + 8#64 →
        fin.getMem a = st.getMem a) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 →
        reg ≠ .x13 → reg ≠ .x15 → fin.getReg reg = st.getReg reg) := by
  obtain ⟨_, hDB, hC1, hC2⟩ := nc_spec W hW Nc
  rw [← hD] at hDB
  rw [← hC] at hC1 hC2
  obtain ⟨_, hGB, _, _⟩ := tailDigits_spec D C Nc hDB hC1 hC2
  rw [← hG] at hGB
  -- setup
  have run1 := run_ns st pc
  obtain ⟨p1, x6a, x4a, x3a, m1, g1⟩ := ns_fields st T pc r10
  set s1 := nsInstructions.foldl execInstrBr st
  -- normalisation
  obtain ⟨s2, st2, run2, p2, x4b, memD, frame2, g2⟩ := run_nlLoop T Nc hT (by omega) W hW Nc 0 s1
    (by omega) (by omega) p1 x3a (by rw [g1 .x14 (by decide) (by decide) (by decide), r14]) x6a x4a
    (by intro x hx; omega) (by intro x _ h2; rw [m1, memW x h2])
  rw [← hC] at x4b
  rw [← hD] at memD
  have keep2 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 →
      s2.getReg reg = st.getReg reg := by
    intro reg a b c d e; rw [g2 reg b c d e, g1 reg a b c]
  -- dispatch
  have run3 := run_dp s2 p2
  obtain ⟨p3, x15c, x6c, m3, g3⟩ := dp_fields s2 T C (by omega) (by omega) p2 x4b
    (by rw [keep2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), r10])
  set s3 := dpInstructions.foldl execInstrBr s2
  have keep3 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x15 →
      s3.getReg reg = st.getReg reg := by
    intro reg a b c d e f; rw [g3 reg c f, keep2 reg a b c d e]
  have x4c : s3.getReg .x4 = BitVec.ofInt 64 C := by rw [g3 .x4 (by decide) (by decide), x4b]
  have x14c : s3.getReg .x14 = tAddr T Nc := by
    rw [keep3 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r14]
  have x3c : s3.getReg .x3 = mask32 := by
    rw [g3 .x3 (by decide) (by decide), g2 .x3 (by decide) (by decide) (by decide) (by decide), x3a]
  have memD3 : ∀ x < Nc, s3.getMem (tAddr T x) = BitVec.ofNat 64 (D x) := by
    intro x hx; rw [m3, memD x hx]
  have frame3 : ∀ a, (∀ x < Nc, a ≠ tAddr T x) → s3.getMem a = st.getMem a := by
    intro a h; rw [m3, frame2 a h, m1]
  -- the two tails
  have tails : ∃ s4 st4 cy4, Runs Program.image s3 s4 st4 cy4 ∧ cy4 ≤ 7 * Nc + 13 ∧ TailOut T Nc G s3 s4 := by
    by_cases neg : C < 0
    · have diff : s3.getReg .x15 ≠ s3.getReg .x0 := by
        have z : s3.getReg .x0 = 0#64 := rfl
        rw [x15c, decide_eq_true neg, z]; decide
      have runB := run_bne_taken s3 4521 .x15 .x0 (BitVec.ofInt 13 40) p3 (by decide) rfl diff
      set s3' := s3.setPC (s3.pc + signExtend13 (BitVec.ofInt 13 40))
      have pB : s3'.pc = BitVec.ofNat 64 (4096 + 4 * 4531) := by show s3.pc + _ = _; rw [p3]; decide
      have dn : decide (C < 0) = true := decide_eq_true neg
      obtain ⟨fin, stZ, cyZ, runZ, cZ, out⟩ := run_zs T Nc hT hNc G D hDB C neg (by omega)
        (by
          intro allz
          obtain ⟨z1, z2⟩ := p2_true_zero D Nc allz
          refine ⟨fun x hx => by rw [hG, tail_lo D C Nc x hx, dn, z1 x hx], ?_⟩
          rw [hG, tail_hi, dn, z2, abs_of_neg neg, add_zero])
        (by
          intro f hf hz hDf
          obtain ⟨b, cl⟩ := p2_neg_closed D hDB f hz hDf Nc hf
          refine ⟨fun x hx => ?_, ?_, fun x h1 h2 => ?_, ?_⟩
          · rw [hG, tail_lo D C Nc x (by omega), dn, cl x (by omega), if_pos hx]
          · rw [hG, tail_lo D C Nc f hf, dn, cl f hf, if_neg (by omega), if_pos rfl]
          · rw [hG, tail_lo D C Nc x h2, dn, cl x h2, if_neg (by omega), if_neg (by omega)]
          · rw [hG, tail_hi, dn, b, abs_of_neg neg]; rfl)
        Nc 0 s3' (by omega) (by omega) (by intro x hx; omega) pB (by rw [reg_pc, x6c])
        (by rw [reg_pc, x14c]) (by rw [reg_pc, x3c]) (by rw [reg_pc, x4c])
        (by intro x hx; rw [mem_pc, memD3 x hx])
      exact ⟨fin, _, _, runB.thenDo runZ, by omega,
        tailOut_trans (fun a _ => mem_pc _ _ a) (fun reg _ _ _ _ => reg_pc _ _ reg) out⟩
    · have same : s3.getReg .x15 = s3.getReg .x0 := by
        rw [x15c, decide_eq_false neg]; rfl
      have runB := run_bne_fall s3 4521 .x15 .x0 _ p3 (by decide) rfl same
      have dn : decide (C < 0) = false := decide_eq_false neg
      set s3' := s3.setPC (BitVec.ofNat 64 (4096 + 4 * (4521 + 1)))
      obtain ⟨pf1, pf2⟩ := p2_false D hDB Nc
      have glo : ∀ x < Nc, G x = D x := by
        intro x hx; rw [hG, tail_lo D C Nc x hx, dn, pf1 x hx]
      obtain ⟨fin, stP, cyP, runP, cP, out⟩ := run_pos T Nc hT hNc1 hNc G hGB C (by omega) (by omega)
        (by rw [hG, tail_hi, dn, pf2, add_zero, abs_of_nonneg (by omega)])
        s3' rfl (by rw [reg_pc, x4c]) (by rw [reg_pc, x14c]) (by rw [reg_pc, x6c])
        (by intro x hx; rw [mem_pc, memD3 x hx, glo x hx])
      exact ⟨fin, _, _, runB.thenDo runP, by omega,
        tailOut_trans (fun a _ => mem_pc _ _ a) (fun reg _ _ _ _ => reg_pc _ _ reg) out⟩
  obtain ⟨s4, st4, cy4, run4, c4, p4, memG4, x12d, frame4, g4⟩ := tails
  have keep4 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 →
      reg ≠ .x15 → s4.getReg reg = st.getReg reg := by
    intro reg a b c d e f h; rw [g4 reg b c e f, keep3 reg a b c d e h]
  have hL := lastNZ_le G (Nc + 1)
  have run5 := run_lzLen s4 T hT p4
    (by rw [keep4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10])
  obtain ⟨p5, m5, g5⟩ := lzLen_fields s4 T (lastNZ G (Nc + 1)) σ (decide (C < 0)) (by omega) p4
    (by rw [keep4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10])
    x12d
    (by rw [keep4 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r5])
    (by rw [g4 .x15 (by decide) (by decide) (by decide) (by decide), x15c])
  set s5 := lzLenEnd s4
  have run6 := AddSubWide.run_jal s5 4563 (BitVec.ofInt 21 (-9476)) p5 (by decide) rfl
  have w0 : workSlot T = wordAddress (workSlot T) 0 := by unfold wordAddress; simp
  have w8 : workSlot T + 8#64 = wordAddress (workSlot T) 8 := rfl
  have wsT : ∀ x ≤ Nc, tAddr T x ≠ workSlot T := by
    intro x hx; rw [w0]; exact wordAddress_ne T _ _ hT (by omega) (by omega) (by omega)
  have ws8 : ∀ x ≤ Nc, tAddr T x ≠ workSlot T + 8#64 := by
    intro x hx; rw [w8]; exact wordAddress_ne T _ _ hT (by omega) (by omega) (by omega)
  have w08 : workSlot T + 8#64 ≠ workSlot T := by
    rw [w8]; conv_rhs => rw [w0]
    exact wordAddress_ne T _ _ hT (by omega) (by omega) (by omega)
  refine ⟨_, _, _, (((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6), by omega,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AddSubWide.jal_pc, p5]; decide
  · intro x hx
    rw [AddSubWide.jal_mem, m5, if_neg (wsT x hx), if_neg (ws8 x hx), memG4 x hx]
  · rw [AddSubWide.jal_mem, m5, if_pos rfl]
  · rw [AddSubWide.jal_mem, m5, if_neg w08, if_pos rfl]
  · intro a h1 h2 h3
    rw [AddSubWide.jal_mem, m5, if_neg h2, if_neg h3, frame4 a h1, frame3 a (fun x hx => h1 x (by omega))]
  · intro reg a b c d e f g h i
    rw [AddSubWide.jal_regs, g5 reg c d h, keep4 reg a b d e f g i]

end HermiteSVP.RiscvCandidate.Lazy
