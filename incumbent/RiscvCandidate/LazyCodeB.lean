import RiscvCandidate.LazyCodeA
import RiscvCandidate.AxpyRun

/-!
Lazy catch-up, part B: the raw accumulation of one pending term (4484..4507) and the loop
over all pending terms.
-/
namespace HermiteSVP.RiscvCandidate.Lazy

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv Axpy
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Raw loop body (4498..4504) and its back branch (4505) -/

def rawInstructions : List Instr :=
  [.LD .x8 .x6 0, .ADD .x4 .x6 .x15, .LD .x4 .x4 0, .MUL .x4 .x9 .x4, .ADD .x8 .x8 .x4, .SD .x6 .x8 0,
   .ADDI .x6 .x6 8]
def rawEnd (state : State) : State := rawInstructions.foldl execInstrBr state

theorem raw_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4498)) :
    (rawEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 4505) ∧
    (rawEnd state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (∀ a, (rawEnd state).getMem a = if a = state.getReg .x6 then
        state.getMem (state.getReg .x6) + state.getReg .x9 * state.getMem (state.getReg .x6 + state.getReg .x15)
      else state.getMem a) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → (rawEnd state).getReg reg = state.getReg reg) := by
  simp only [rawEnd, rawInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero]
  refine ⟨by bv_omega, trivial, fun _ => trivial, ?_⟩
  intro reg h4 h6 h8; cases reg <;> simp_all [reg_zero]

theorem tAddr_shift (T S x : Nat) : tAddr T x + (workSlot S - workSlot T) = tAddr S x := by
  unfold tAddr wordAddress; ring

theorem run_raw (state : State) (T S x : Nat) (hT : T < 288) (hS : S < 288) (hx : x < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4498))
    (r6 : state.getReg .x6 = tAddr T x) (r15 : state.getReg .x15 = workSlot S - workSlot T) :
    Runs Program.image state (rawEnd state) 7 10 := by
  have sh := tAddr_shift T S x
  have h := run_pathPriced rawInstructions [4498,4499,4500,4501,4502,4503,4504] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [rawInstructions, execInstrBr, MachineState.setPC, MachineState.setReg] at pc ⊢ <;>
      simp [pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ T (16 + 8 * x) hT (by omega) (by omega) ?_
        simp [rawInstructions, r6, ext0', tAddr]
      · rfl
      · refine load_valid _ _ _ _ S (16 + 8 * x) hS (by omega) (by omega) ?_
        simp [rawInstructions, execInstrBr, reg_pc, reg_set, r6, r15, ext0']
        rw [sh]; rfl
      · rfl
      · rfl
      · refine store_valid _ _ _ _ T (16 + 8 * x) hT (by omega) (by omega) ?_
        simp [rawInstructions, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr]
      · rfl)
  exact h

def headInstructions : List Instr :=
  [.LD .x9 .x16 0, .LD .x11 .x16 8, .ADD .x11 .x11 .x22, .LD .x7 .x11 0, .LD .x13 .x11 8,
   .XOR .x7 .x7 .x5, .SUB .x7 .x0 .x7, .XOR .x9 .x9 .x7, .SUB .x9 .x9 .x7, .SUB .x15 .x11 .x10,
   .ADDI .x6 .x10 16, .SLLI .x13 .x13 3, .ADD .x13 .x13 .x6]

theorem list8 (r : Nat) : listAddr (16 + 16 * r) + 8#64 = listAddr (24 + 16 * r) := by
  unfold listAddr wordAddress; rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]; congr 2; try omega

theorem neg_fix (w : BitVec 64) : (w ^^^ (0#64 - 1#64)) - (0#64 - 1#64) = -w := by
  rw [BitVec.zero_sub, show -(1#64) = BitVec.allOnes 64 by decide, BitVec.xor_allOnes, BitVec.neg_eq_not_add]
  rw [show (BitVec.allOnes 64) = -(1#64) by decide, BitVec.sub_neg]

/-- Signed multiplier of a term: `e = -q` when the signs agree, `q` otherwise. -/
def emul2 (q : ℤ) (ρ σ : Bool) : ℤ := if ρ ^^ σ then q else -q

theorem signFix (q : ℤ) (ρ σ : Bool) :
    (BitVec.ofInt 64 (-q) ^^^ (0#64 - (bitWord ρ ^^^ bitWord σ))) - (0#64 - (bitWord ρ ^^^ bitWord σ)) =
      BitVec.ofInt 64 (emul2 q ρ σ) := by
  have hx : bitWord ρ ^^^ bitWord σ = bitWord (ρ ^^ σ) := by cases ρ <;> cases σ <;> decide
  rw [hx, emul2]
  cases h : (ρ ^^ σ)
  · simp [bitWord]
  · simp only [bitWord, if_true]
    rw [neg_fix, BitVec.ofInt_neg, neg_neg]

theorem head_fields (st : State) (r j c T S LS : Nat) (q : ℤ) (ρ σ : Bool) (hj : j < 8) (hc : c < 8)
    (hS : S = 64 + 8 * j + c) (hLS : LS ≤ 400)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4484))
    (r16 : st.getReg .x16 = listAddr (16 + 16 * r)) (r22 : st.getReg .x22 = BitVec.ofNat 64 (4096 * c))
    (r5 : st.getReg .x5 = bitWord σ) (r10 : st.getReg .x10 = workSlot T)
    (mq : st.getMem (listAddr (16 + 16 * r)) = BitVec.ofInt 64 (-q))
    (mj : st.getMem (listAddr (24 + 16 * r)) = workSlot (64 + 8 * j))
    (ms : st.getMem (workSlot S) = bitWord ρ) (ml : st.getMem (workSlot S + 8#64) = BitVec.ofNat 64 LS) :
    (headInstructions.foldl execInstrBr st).pc = BitVec.ofNat 64 (4096 + 4 * 4497) ∧
    (headInstructions.foldl execInstrBr st).getReg .x9 = BitVec.ofInt 64 (emul2 q ρ σ) ∧
    (headInstructions.foldl execInstrBr st).getReg .x15 = workSlot S - workSlot T ∧
    (headInstructions.foldl execInstrBr st).getReg .x6 = tAddr T 0 ∧
    (headInstructions.foldl execInstrBr st).getReg .x13 = tAddr T LS ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x15 →
      (headInstructions.foldl execInstrBr st).getReg reg = st.getReg reg) ∧
    (∀ a, (headInstructions.foldl execInstrBr st).getMem a = st.getMem a) := by
  have l8 := list8 r
  have ra := rowSlot_add j c hj hc
  rw [← hS] at ra
  have t2 : BitVec.ofNat 64 LS <<< (3 : BitVec 6).toNat + tAddr T 0 = tAddr T LS := by
    rw [BitVec.add_comm]; exact tAddr_shl T LS hLS
  have sf := signFix q ρ σ
  simp only [headInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r16, r22, r5, r10,
    reg_zero, ext0, ext8, BitVec.add_zero, mq, l8, mj, ra, ms, ml, tAddr0', t2, sf]
  refine ⟨by bv_omega, trivial, trivial, trivial, trivial, ?_, fun _ => trivial⟩
  intro reg a b c d e f; cases reg <;> simp_all [reg_zero]

theorem run_head (st : State) (r j c T S : Nat) (hr : r < 8) (hj : j < 8) (hc : c < 8)
    (hS : S = 64 + 8 * j + c) (hS' : S < 288)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4484))
    (r16 : st.getReg .x16 = listAddr (16 + 16 * r)) (r22 : st.getReg .x22 = BitVec.ofNat 64 (4096 * c))
    (mj : st.getMem (listAddr (24 + 16 * r)) = workSlot (64 + 8 * j)) :
    Runs Program.image st (headInstructions.foldl execInstrBr st) 13 13 := by
  have l8 := list8 r
  have ra := rowSlot_add j c hj hc
  rw [← hS] at ra
  apply run_path headInstructions [4484,4485,4486,4487,4488,4489,4490,4491,4492,4493,4494,4495,4496] st rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [headInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · refine load_valid _ _ _ _ 270 (16 + 16 * r) (by decide) (by omega) (by omega) ?_
      simp [headInstructions, r16, ext0']; rfl
    · refine load_valid _ _ _ _ 270 (24 + 16 * r) (by decide) (by omega) (by omega) ?_
      simp [headInstructions, execInstrBr, reg_set, r16, ext8']; rw [l8]; rfl
    · rfl
    · refine load_valid _ _ _ _ S 0 hS' (by decide) (by decide) ?_
      simp [headInstructions, execInstrBr, reg_set, r16, r22, ext8', ext0', l8, mj, ra, wordAddress]
    · refine load_valid _ _ _ _ S 8 hS' (by decide) (by decide) ?_
      simp [headInstructions, execInstrBr, reg_set, r16, r22, ext8', l8, mj, ra, wordAddress]
    all_goals rfl
  · intro i; fin_cases i <;> rfl

theorem word_mac (a e : ℤ) (b : ℕ) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 e * BitVec.ofNat 64 b = BitVec.ofInt 64 (a + e * b) := by
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]

theorem run_rawLoop (T S : ℕ) (hT : T < 288) (hS : S < 288) (TS : T ≠ S) (n : ℕ) (hn : n ≤ 256)
    (W : ℕ → ℤ) (e : ℤ) (sd : ℕ → ℕ) :
    ∀ (cnt i : ℕ) (st : State), i + cnt = n → 0 < cnt →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 4498) →
      st.getReg .x6 = tAddr T i → st.getReg .x13 = tAddr T n →
      st.getReg .x15 = workSlot S - workSlot T → st.getReg .x9 = BitVec.ofInt 64 e →
      (∀ x, i ≤ x → x < n → st.getMem (tAddr T x) = BitVec.ofInt 64 (W x)) →
      (∀ x < n, st.getMem (tAddr S x) = BitVec.ofNat 64 (sd x)) →
      ∃ fin, Runs Program.image st fin (8 * cnt) (11 * cnt) ∧
        fin.pc = BitVec.ofNat 64 (4096 + 4 * 4506) ∧ fin.getReg .x6 = tAddr T n ∧
        (∀ x, i ≤ x → x < n → fin.getMem (tAddr T x) = BitVec.ofInt 64 (W x + e * sd x)) ∧
        (∀ a, (∀ x, i ≤ x → x < n → a ≠ tAddr T x) → fin.getMem a = st.getMem a) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → fin.getReg reg = st.getReg reg) := by
  intro cnt
  induction cnt with
  | zero => intro i st h h0; omega
  | succ cnt ih =>
    intro i st total _ pc r6 r13 r15 r9 memW memS
    have run1 := run_raw st T S i hT hS (by omega) pc r6 r15
    obtain ⟨p1, x6, m1, g1⟩ := raw_fields st pc
    set s1 := rawEnd st
    have val : st.getMem (st.getReg .x6) + st.getReg .x9 * st.getMem (st.getReg .x6 + st.getReg .x15) =
        BitVec.ofInt 64 (W i + e * sd i) := by
      rw [r6, r15, tAddr_shift, memW i le_rfl (by omega), memS i (by omega), r9, word_mac]
    have mem1 : ∀ a, s1.getMem a = if a = tAddr T i then BitVec.ofInt 64 (W i + e * sd i) else st.getMem a := by
      intro a; rw [m1, r6, ← r6, val, r6]
    have x6' : s1.getReg .x6 = tAddr T (i + 1) := by rw [x6, r6, tAddr_succ]
    have x13' : s1.getReg .x13 = tAddr T n := by rw [g1 .x13 (by decide) (by decide) (by decide), r13]
    by_cases last : cnt = 0
    · subst last
      have same : s1.getReg .x6 = s1.getReg .x13 := by rw [x6', x13', show i + 1 = n by omega]
      have run2 := run_bne_fall s1 4505 .x6 .x13 _ p1 (by decide) rfl same
      refine ⟨_, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x6', show i + 1 = n by omega]
      · intro x h1 h2
        have : x = i := by omega
        subst this; rw [mem_pc, mem1, if_pos rfl]
      · intro a h; rw [mem_pc, mem1, if_neg (h i le_rfl (by omega))]
      · intro reg a b c; rw [reg_pc, g1 reg a b c]
    · have diff : s1.getReg .x6 ≠ s1.getReg .x13 := by
        rw [x6', x13']; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 4505 .x6 .x13 (BitVec.ofInt 13 (-28)) p1 (by decide) rfl diff
      set s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-28)))
      have p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4498) := by
        show s1.pc + _ = _; rw [p1]; decide
      have keep : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → s2.getReg reg = st.getReg reg := by
        intro reg a b c; rw [reg_pc, g1 reg a b c]
      obtain ⟨fin, run3, pc3, x6f, memf, frame, regs3⟩ :=
        ih (i + 1) s2 (by omega) (by omega) p2 (by rw [reg_pc, x6'])
          (by rw [reg_pc, x13'])
          (by rw [keep .x15 (by decide) (by decide) (by decide), r15])
          (by rw [keep .x9 (by decide) (by decide) (by decide), r9])
          (by intro x h1 h2; rw [mem_pc, mem1, if_neg (tAddr_ne T x i hT (by omega) (by omega) (by omega)),
                memW x (by omega) h2])
          (by intro x hx; rw [mem_pc, mem1, if_neg (tAddr_cross T S i x hT hS (by omega) (by omega) TS).symm,
                memS x hx])
      refine ⟨fin, by rw [show 8 * (cnt + 1) = 7 + 1 + 8 * cnt by ring,
          show 11 * (cnt + 1) = 10 + 1 + 11 * cnt by ring]; exact (run1.thenDo run2).thenDo run3,
        pc3, x6f, ?_, ?_, ?_⟩
      · intro x h1 h2
        by_cases hx : x = i
        · subst hx
          rw [frame _ (fun y hy1 hy2 => tAddr_ne T _ _ hT (by omega) (by omega) (by omega)), mem_pc, mem1, if_pos rfl]
        · exact memf x (by omega) h2
      · intro a h
        rw [frame a (fun y hy1 hy2 => h y (by omega) hy2), mem_pc, mem1, if_neg (h i le_rfl (by omega))]
      · intro reg a b c; rw [regs3 reg a b c, keep reg a b c]

/-! ### The loop over the pending terms -/

def accW (e : ℕ → ℤ) (sd : ℕ → ℕ → ℕ) (L : ℕ → ℕ) : (ℕ → ℤ) → ℕ → ℕ → (ℕ → ℤ)
  | W, _, 0 => W
  | W, r, cnt + 1 => accW e sd L (addTerm W (e r) (sd r) (L r)) (r + 1) cnt

theorem stores_keep {a b : State} {addr : BitVec 64} {neg : Bool} {ds : List ℕ}
    (h : ∀ off < 4096, b.getMem (wordAddress addr off) = a.getMem (wordAddress addr off))
    (st : Stores a addr neg ds) : Stores b addr neg ds := by
  have sign : b.getMem addr = a.getMem addr := by simpa [wordAddress] using h 0 (by decide)
  have length : b.getMem (addr + 8#64) = a.getMem (addr + 8#64) := h 8 (by decide)
  refine ⟨sign.trans st.1, length.trans st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, ?_⟩
  intro i
  exact (h (16 + 8 * i.val) (by have := st.2.2.1; change ds.length ≤ 256 at this; omega)).trans
    (st.2.2.2.2.2.2 i)

/-- Data of pending entry `r` as seen from column `c` of target slot `T`. -/
structure EntryOK (st : State) (c T : ℕ) (q : ℤ) (j : ℕ) (ρ : Bool) (ds : List ℕ) (r N : ℕ) : Prop where
  mq : st.getMem (listAddr (16 + 16 * r)) = BitVec.ofInt 64 (-q)
  mj : st.getMem (listAddr (24 + 16 * r)) = workSlot (64 + 8 * j)
  hj : j < 8
  ne : 64 + 8 * j + c ≠ T
  stored : Stores st (workSlot (64 + 8 * j + c)) ρ ds
  len : ds.length ≤ N

theorem run_terms (T c N R NS : ℕ) (hT : T < 288) (hT' : T ≠ 270) (hc : c < 8) (hN : N ≤ 256) (hR : R < 8)
    (σ : Bool) (q : ℕ → ℤ) (jr : ℕ → ℕ) (ρ : ℕ → Bool) (ds : ℕ → List ℕ)
    (hNS : ∀ r < R, (ds r).length ≤ NS) :
    ∀ (cnt r : ℕ) (st : State) (W : ℕ → ℤ), r + cnt = R → 0 < cnt →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 4484) →
      st.getReg .x16 = listAddr (16 + 16 * r) → st.getReg .x17 = listAddr (16 + 16 * R) →
      st.getReg .x22 = BitVec.ofNat 64 (4096 * c) → st.getReg .x5 = bitWord σ →
      st.getReg .x10 = workSlot T →
      (∀ x < N, st.getMem (tAddr T x) = BitVec.ofInt 64 (W x)) →
      (∀ r', r ≤ r' → r' < R → EntryOK st c T (q r') (jr r') (ρ r') (ds r') r' N) →
      ∃ fin steps cycles, Runs Program.image st fin steps cycles ∧ cycles ≤ cnt * (16 + 11 * NS) ∧
        fin.pc = BitVec.ofNat 64 (4096 + 4 * 4508) ∧
        (∀ x < N, fin.getMem (tAddr T x) = BitVec.ofInt 64
          (accW (fun r => emul2 (q r) (ρ r) σ) (fun r x => (ds r).getD x 0) (fun r => (ds r).length) W r cnt x)) ∧
        (∀ a, (∀ x < N, a ≠ tAddr T x) → fin.getMem a = st.getMem a) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x13 →
          reg ≠ .x15 → reg ≠ .x16 → fin.getReg reg = st.getReg reg) := by
  intro cnt
  induction cnt with
  | zero => intro r st W h h0; omega
  | succ cnt ih =>
    intro r st W total _ pc r16 r17 r22 r5 r10 memW entries
    obtain ⟨mq, mj, hj, ne, stS, lenS⟩ := entries r le_rfl (by omega)
    set S := 64 + 8 * jr r + c with hSdef
    set L := (ds r).length with hL
    have hS : S < 288 := by omega
    have hS' : S ≠ 270 := by omega
    have ms : st.getMem (workSlot S) = bitWord (ρ r) := by rw [stS.1, bitWord_eq]
    have ml : st.getMem (workSlot S + 8#64) = BitVec.ofNat 64 L := stS.2.1
    have run1 := run_head st r (jr r) c T S (by omega) hj hc rfl hS pc r16 r22 mj
    obtain ⟨p1, x9, x15, x6, x13, g1, m1⟩ :=
      head_fields st r (jr r) c T S L (q r) (ρ r) σ hj hc rfl (by omega) pc r16 r22 r5 r10 mq mj ms ml
    set s1 := headInstructions.foldl execInstrBr st
    -- raw accumulation (possibly empty)
    have rawPart : ∃ s2 st2 cy2, Runs Program.image s1 s2 st2 cy2 ∧ cy2 ≤ 1 + 11 * L ∧
        s2.pc = BitVec.ofNat 64 (4096 + 4 * 4506) ∧
        (∀ x < N, s2.getMem (tAddr T x) = BitVec.ofInt 64
          (addTerm W (emul2 (q r) (ρ r) σ) (fun x => (ds r).getD x 0) L x)) ∧
        (∀ a, (∀ x < N, a ≠ tAddr T x) → s2.getMem a = st.getMem a) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x13 →
          reg ≠ .x15 → s2.getReg reg = st.getReg reg) := by
      by_cases hL0 : L = 0
      · have same : s1.getReg .x6 = s1.getReg .x13 := by rw [x6, x13, hL0]
        have rb := run_beq_taken s1 4497 .x6 .x13 36 p1 (by decide) rfl same
        refine ⟨_, _, _, rb, by omega, ?_, ?_, ?_, ?_⟩
        · show s1.pc + _ = _; rw [p1]; decide
        · intro x hx
          rw [mem_pc, m1, memW x hx]
          unfold addTerm; rw [if_neg (by omega)]
        · intro a _; rw [mem_pc, m1]
        · intro reg a b c d e f g h; rw [reg_pc, g1 reg b c e f g h]
      · have diff : s1.getReg .x6 ≠ s1.getReg .x13 := by
          rw [x6, x13]; exact tAddr_ne T 0 L hT (by omega) (by omega) (by omega)
        have rb := run_beq_fall s1 4497 .x6 .x13 36 p1 (by decide) rfl diff
        set s1' := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (4497 + 1)))
        obtain ⟨s2, rr, pr, x6r, memr, framer, regsr⟩ :=
          run_rawLoop T S hT hS (Ne.symm ne) L (by have := stS.2.2.1; change L ≤ 256 at this; omega)
            W (emul2 (q r) (ρ r) σ) (fun x => (ds r).getD x 0) L 0 s1' (by omega) (by omega) rfl
            (by rw [reg_pc, x6]) (by rw [reg_pc, x13]) (by rw [reg_pc, x15]) (by rw [reg_pc, x9])
            (by intro x _ hx; rw [mem_pc, m1, memW x (by omega)])
            (by intro x hx; rw [mem_pc, m1]; exact (stores_digits stS x hx))
        refine ⟨s2, _, _, rb.thenDo rr, by omega, pr, ?_, ?_, ?_⟩
        · intro x hx
          unfold addTerm
          by_cases hxL : x < L
          · rw [if_pos hxL, memr x (by omega) hxL]
          · rw [if_neg hxL, framer _ (fun y _ hy => tAddr_ne T x y hT (by omega) (by omega) (by omega)),
              mem_pc, m1, memW x hx]
        · intro a h
          rw [framer a (fun y _ hy => h y (by omega)), mem_pc, m1]
        · intro reg a b c d e f g h
          rw [regsr reg a b d, reg_pc, g1 reg b c e f g h]
    obtain ⟨s2, st2, cy2, run2, cost2, p2, mem2, frame2, regs2⟩ := rawPart
    -- advance the entry pointer
    have run3 := run_alu1 s2 4506 (.ADDI .x16 .x16 16) (by decide) p2 rfl rfl rfl
    obtain ⟨p3, x16', g3, m3⟩ := addi_fields s2 .x16 .x16 16 (by decide)
    set s3 := execInstrBr s2 (.ADDI .x16 .x16 16)
    have p3' : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4507) := by rw [p3, p2, pc_step]
    have nextPtr : s3.getReg .x16 = listAddr (16 + 16 * (r + 1)) := by
      rw [x16', regs2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), r16, ext16]
      unfold listAddr wordAddress; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; try omega
    have keep3 : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x13 →
        reg ≠ .x15 → reg ≠ .x16 → s3.getReg reg = st.getReg reg := by
      intro reg a b c d e f g h i; rw [g3 reg i, regs2 reg a b c d e f g h]
    have mem3 : ∀ a, s3.getMem a = s2.getMem a := m3
    by_cases last : cnt = 0
    · subst last
      have same : s3.getReg .x16 = s3.getReg .x17 := by
        rw [nextPtr, keep3 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), r17, show r + 1 = R by omega]
      have run4 := run_bne_fall s3 4507 .x16 .x17 _ p3' (by decide) rfl same
      refine ⟨_, _, _, (run2.thenDo run3).thenDo run4 |> run1.thenDo, ?_, rfl, ?_, ?_, ?_⟩
      · have : L ≤ NS := hNS r (by omega)
        have : 11 * L ≤ 11 * NS := Nat.mul_le_mul_left _ this
        omega
      · intro x hx; rw [mem_pc, mem3, mem2 x hx]; rfl
      · intro a h; rw [mem_pc, mem3, frame2 a h]
      · intro reg a b c d e f g h i; rw [reg_pc, keep3 reg a b c d e f g h i]
    · have diff : s3.getReg .x16 ≠ s3.getReg .x17 := by
        rw [nextPtr, keep3 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), r17]
        exact listAddr_ne _ _ (by omega) (by omega) (by omega)
      have run4 := run_bne_taken s3 4507 .x16 .x17 (BitVec.ofInt 13 (-92)) p3' (by decide) rfl diff
      set s4 := s3.setPC (s3.pc + signExtend13 (BitVec.ofInt 13 (-92)))
      have p4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 4484) := by show s3.pc + _ = _; rw [p3']; decide
      have keep4 : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x11 →
          reg ≠ .x13 → reg ≠ .x15 → reg ≠ .x16 → s4.getReg reg = st.getReg reg := by
        intro reg a b c d e f g h i; rw [reg_pc, keep3 reg a b c d e f g h i]
      have frame4 : ∀ a, (∀ x < N, a ≠ tAddr T x) → s4.getMem a = st.getMem a := by
        intro a h; rw [mem_pc, mem3, frame2 a h]
      have slotKeep : ∀ S', S' < 288 → S' ≠ T → ∀ off < 4096,
          s4.getMem (wordAddress (workSlot S') off) = st.getMem (wordAddress (workSlot S') off) := by
        intro S' h1 h2 off hoff
        exact frame4 _ (fun x hx => slots_ne S' T off (16 + 8 * x) h1 hT hoff (by omega) h2)
      obtain ⟨fin, st5, cy5, run5, cost5, p5, mem5, frame5, regs5⟩ :=
        ih (r + 1) s4 (addTerm W (emul2 (q r) (ρ r) σ) (fun x => (ds r).getD x 0) L) (by omega) (by omega)
          p4 (by rw [reg_pc, nextPtr])
          (by rw [keep4 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), r17])
          (by rw [keep4 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), r22])
          (by rw [keep4 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), r5])
          (by rw [keep4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), r10])
          (by intro x hx; rw [mem_pc, mem3, mem2 x hx])
          (by
            intro r' h1 h2
            obtain ⟨mq', mj', hj', ne', stS', lenS'⟩ := entries r' (by omega) h2
            refine ⟨?_, ?_, hj', ne', stores_keep (slotKeep _ (by omega) ne') stS', lenS'⟩
            · rw [show listAddr (16 + 16 * r') = wordAddress (workSlot 270) (16 + 16 * r') from rfl,
                slotKeep 270 (by decide) (Ne.symm hT') _ (by omega)]; exact mq'
            · rw [show listAddr (24 + 16 * r') = wordAddress (workSlot 270) (24 + 16 * r') from rfl,
                slotKeep 270 (by decide) (Ne.symm hT') _ (by omega)]; exact mj')
      refine ⟨fin, _, _, (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, ?_, p5, ?_, ?_, ?_⟩
      · have : L ≤ NS := hNS r (by omega)
        have : 11 * L ≤ 11 * NS := Nat.mul_le_mul_left _ this
        rw [Nat.succ_mul]; omega
      · intro x hx; rw [mem5 x hx]; rfl
      · intro a h; rw [frame5 a h, frame4 a h]
      · intro reg a b c d e f g h i; rw [regs5 reg a b c d e f g h i, keep4 reg a b c d e f g h i]

end HermiteSVP.RiscvCandidate.Lazy
