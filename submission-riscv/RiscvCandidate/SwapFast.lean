import RiscvCandidate.LcmpCode
import RiscvCandidate.ExactDivWork
import RiscvCandidate.AddSubWideRun
import RiscvCandidate.MainLovaszBlocks
import RiscvCandidate.ProgramFast
import RiscvCandidate.MainSwapRowsControl
import RiscvCandidate.MulWideFirst
import RiscvCandidate.ProgramFast

/-!
Row exchange of the swap step (image indices 2273..2343, entered by the jump at 360).

The basis rows `k-1` and `k` (cells `8(k-1)+c` and `8k+c`, `c < n`) are exchanged three words
per cell (sign, length, one limb), and the coefficient prefixes (cells `64+8(k-1)+c` and
`64+8k+c`, `c < k-1`) nine words per cell (sign, length, seven limbs). Each word is swapped by
two loads and two stores; the stored integers move with their canonical words, because their
lengths are bounded by the widths of the exchanged values.
-/
namespace HermiteSVP.RiscvCandidate.SwapFast

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
  ExactDivMath MulWide
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-! ### One swapped word -/

def grpI (o : BitVec 12) : List Instr :=
  [.LD .x10 .x5 o, .LD .x11 .x6 o, .SD .x5 .x11 o, .SD .x6 .x10 o]
def grp (o : BitVec 12) (state : State) : State := (grpI o).foldl execInstrBr state

theorem grp_fields (state : State) (o : BitVec 12) :
    (grp o state).pc = state.pc + 4#64 + 4#64 + 4#64 + 4#64 ∧
    (∀ reg, reg ≠ .x10 → reg ≠ .x11 → (grp o state).getReg reg = state.getReg reg) ∧
    (∀ address, (grp o state).getMem address =
      if address = state.getReg .x6 + signExtend12 o then state.getMem (state.getReg .x5 + signExtend12 o)
      else if address = state.getReg .x5 + signExtend12 o then state.getMem (state.getReg .x6 + signExtend12 o)
      else state.getMem address) := by
  simp only [grp, grpI, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc, reg_set, mem_pc,
    MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, reduceCtorEq, ↓reduceIte]
  refine ⟨?_, ?_, fun _ => ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h10 h11; cases reg <;> simp_all [reg_zero]

theorem slot_word_ne (S T p q : Nat) (hS : S < 288) (hT : T < 288) (hp : p < 4096) (hq : q < 4096)
    (h : S ≠ T ∨ p ≠ q) : wordAddress (workSlot S) p ≠ wordAddress (workSlot T) q := by
  by_cases e : S = T
  · subst e
    have hpq : p ≠ q := by omega
    exact ExactDiv.wordAddress_ne S p q hS hp.le hq.le hpq
  · exact ExactDiv.slots_ne S T p q hS hT hp hq e

theorem run_grp (state : State) (idx S T off : Nat) (o : BitVec 12) (hS : S < 288) (hT : T < 288)
    (aligned : off % 8 = 0) (room : off + 8 ≤ 4096) (ho : signExtend12 o = BitVec.ofNat 64 off)
    (hidx : idx < 2 ^ 30)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (r5 : state.getReg .x5 = workSlot S) (r6 : state.getReg .x6 = workSlot T)
    (d0 : (fastCode (idx)).bind decodeInstruction = some (.base (.LD .x10 .x5 o)))
    (d1 : (fastCode (idx + 1)).bind decodeInstruction = some (.base (.LD .x11 .x6 o)))
    (d2 : (fastCode (idx + 2)).bind decodeInstruction = some (.base (.SD .x5 .x11 o)))
    (d3 : (fastCode (idx + 3)).bind decodeInstruction = some (.base (.SD .x6 .x10 o))) :
    Runs Program.image state (grp o state) 4 4 := by
  have a5 : state.getReg .x5 + signExtend12 o = wordAddress (workSlot S) off := by
    rw [r5, ho]; rfl
  have a6 : state.getReg .x6 + signExtend12 o = wordAddress (workSlot T) off := by
    rw [r6, ho]; rfl
  apply run_path (grpI o) [idx, idx + 1, idx + 2, idx + 3] state rfl
  · intro i; fin_cases i
    · exact d0
    · exact d1
    · exact d2
    · exact d3
  · intro i; fin_cases i <;>
      simp [grpI, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem, pc] <;> bv_omega
  · intro i; fin_cases i <;> simp <;> omega
  · intro i; fin_cases i
    · exact ExactDiv.load_valid _ _ _ _ S off hS aligned room (by simpa [grpI] using a5)
    · exact ExactDiv.load_valid _ _ _ _ T off hT aligned room (by
        simpa [grpI, execInstrBr, reg_pc, reg_set] using a6)
    · exact ExactDiv.store_valid _ _ _ _ S off hS aligned room (by
        simpa [grpI, execInstrBr, reg_pc, reg_set] using a5)
    · exact ExactDiv.store_valid _ _ _ _ T off hT aligned room (by
        simpa [grpI, execInstrBr, reg_pc, reg_set, reg_setMem] using a6)
  · intro i; fin_cases i <;> rfl

/-! ### All words of one cell -/

/-- The decoded instructions of the unrolled word swaps starting at image index `G`. -/
def GroupsDecoded (G W : Nat) : Prop :=
  ∀ i < W,
    signExtend12 (BitVec.ofNat 12 (8 * i)) = BitVec.ofNat 64 (8 * i) ∧
    (fastCode (G + 4 * i)).bind decodeInstruction =
      some (.base (.LD .x10 .x5 (BitVec.ofNat 12 (8 * i)))) ∧
    (fastCode (G + 4 * i + 1)).bind decodeInstruction =
      some (.base (.LD .x11 .x6 (BitVec.ofNat 12 (8 * i)))) ∧
    (fastCode (G + 4 * i + 2)).bind decodeInstruction =
      some (.base (.SD .x5 .x11 (BitVec.ofNat 12 (8 * i)))) ∧
    (fastCode (G + 4 * i + 3)).bind decodeInstruction =
      some (.base (.SD .x6 .x10 (BitVec.ofNat 12 (8 * i))))

/-- Words `i < m` of the slots `S` and `T` have been exchanged. -/
def Swapped (start finish : State) (S T m : Nat) : Prop :=
  ∀ i < m, finish.getMem (wordAddress (workSlot S) (8 * i)) = start.getMem (wordAddress (workSlot T) (8 * i)) ∧
    finish.getMem (wordAddress (workSlot T) (8 * i)) = start.getMem (wordAddress (workSlot S) (8 * i))

theorem run_groups (G W S T : Nat) (hS : S < 288) (hT : T < 288) (hST : S ≠ T) (hW : 8 * W ≤ 4096)
    (hG : G + 4 * W < 2 ^ 30) (dec : GroupsDecoded G W) (start : State)
    (pc : start.pc = BitVec.ofNat 64 (4096 + 4 * G))
    (r5 : start.getReg .x5 = workSlot S) (r6 : start.getReg .x6 = workSlot T) :
    ∀ m, m ≤ W → ∃ finish, Runs Program.image start finish (4 * m) (4 * m) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * (G + 4 * m)) ∧
      (∀ reg, reg ≠ .x10 → reg ≠ .x11 → finish.getReg reg = start.getReg reg) ∧
      Swapped start finish S T m ∧
      (∀ address, (∀ i < m, address ≠ wordAddress (workSlot S) (8 * i) ∧
          address ≠ wordAddress (workSlot T) (8 * i)) → finish.getMem address = start.getMem address) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨start, Runs.zero _ _, by simpa using pc, fun _ _ _ => rfl, fun i hi => by omega,
      fun _ _ => rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨s, run, spc, sreg, sswap, sframe⟩ := ih (by omega)
    obtain ⟨ext, d0, d1, d2, d3⟩ := dec m (by omega)
    have s5 : s.getReg .x5 = workSlot S := by rw [sreg .x5 (by decide) (by decide), r5]
    have s6 : s.getReg .x6 = workSlot T := by rw [sreg .x6 (by decide) (by decide), r6]
    have step := run_grp s (G + 4 * m) S T (8 * m) (BitVec.ofNat 12 (8 * m)) hS hT (by omega) (by omega)
      ext (by omega) spc s5 s6 d0 d1 d2 d3
    have f := grp_fields s (BitVec.ofNat 12 (8 * m))
    have aS : s.getReg .x5 + signExtend12 (BitVec.ofNat 12 (8 * m)) = wordAddress (workSlot S) (8 * m) := by
      rw [s5, ext]; rfl
    have aT : s.getReg .x6 + signExtend12 (BitVec.ofNat 12 (8 * m)) = wordAddress (workSlot T) (8 * m) := by
      rw [s6, ext]; rfl
    rw [aS, aT] at f
    have nST : ∀ i j, i < W → j < W →
        wordAddress (workSlot S) (8 * i) ≠ wordAddress (workSlot T) (8 * j) := fun i j hi hj =>
      slot_word_ne S T _ _ hS hT (by omega) (by omega) (Or.inl hST)
    have nSS : ∀ i j, i < W → j < W → i ≠ j →
        wordAddress (workSlot S) (8 * i) ≠ wordAddress (workSlot S) (8 * j) := fun i j hi hj h =>
      slot_word_ne S S _ _ hS hS (by omega) (by omega) (Or.inr (by omega))
    have nTT : ∀ i j, i < W → j < W → i ≠ j →
        wordAddress (workSlot T) (8 * i) ≠ wordAddress (workSlot T) (8 * j) := fun i j hi hj h =>
      slot_word_ne T T _ _ hT hT (by omega) (by omega) (Or.inr (by omega))
    refine ⟨grp _ s, run.thenDo step, ?_, ?_, ?_, ?_⟩
    · rw [f.1, spc]; bv_omega
    · intro reg a b; rw [f.2.1 reg a b, sreg reg a b]
    · intro i hi
      by_cases e : i = m
      · subst e
        refine ⟨?_, ?_⟩
        · rw [f.2.2, if_neg (nST i i (by omega) (by omega)), if_pos rfl,
            sframe _ (fun j hj => ⟨(nST j i (by omega) (by omega)).symm, nTT i j (by omega) (by omega) (by omega)⟩)]
        · rw [f.2.2, if_pos rfl,
            sframe _ (fun j hj => ⟨nSS i j (by omega) (by omega) (by omega), nST i j (by omega) (by omega)⟩)]
      · obtain ⟨e1, e2⟩ := sswap i (by omega)
        refine ⟨?_, ?_⟩
        · rw [f.2.2, if_neg (nST i m (by omega) (by omega)), if_neg (nSS i m (by omega) (by omega) e), e1]
        · rw [f.2.2, if_neg (nTT i m (by omega) (by omega) e),
            if_neg (fun h => nST m i (by omega) (by omega) h.symm), e2]
    · intro address outside
      obtain ⟨o1, o2⟩ := outside m (by omega)
      rw [f.2.2, if_neg o2, if_neg o1, sframe address (fun i hi => outside i (by omega))]

/-! ### The cell loop -/

set_option maxRecDepth 100000 in
theorem workSlot_succ (i : Nat) : workSlot i + 4096#64 = workSlot (i + 1) := by
  unfold workSlot indexedSlot
  rw [show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl, BitVec.ofNat_add_ofNat]
  rw [show Program.basisBase + 4096 * (i + 1) = Program.basisBase + 4096 * i + 4096 by ring]

theorem workSlot_ne (i j : Nat) (hi : i < 288) (hj : j < 288) (h : i ≠ j) : workSlot i ≠ workSlot j := by
  intro e
  have := congrArg BitVec.toNat e
  rw [workSlot_toNat i hi, workSlot_toNat j hj] at this
  omega

def advI : List Instr := [.ADD .x5 .x5 .x9, .ADD .x6 .x6 .x9]
def adv (state : State) : State := advI.foldl execInstrBr state

theorem adv_fields (state : State) :
    (adv state).pc = state.pc + 4#64 + 4#64 ∧
    (adv state).getReg .x5 = state.getReg .x5 + state.getReg .x9 ∧
    (adv state).getReg .x6 = state.getReg .x6 + state.getReg .x9 ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → (adv state).getReg reg = state.getReg reg) ∧
    (∀ address, (adv state).getMem address = state.getMem address) := by
  simp only [adv, advI, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc, reg_set, mem_pc,
    MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h5 h6; cases reg <;> simp_all [reg_zero]

theorem run_adv (state : State) (idx : Nat) (hidx : idx < 2 ^ 30)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (d0 : (fastCode (idx)).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x9)))
    (d1 : (fastCode (idx + 1)).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x9))) :
    Runs Program.image state (adv state) 2 2 := by
  apply run_path advI [idx, idx + 1] state rfl
  · intro i; fin_cases i
    · exact d0
    · exact d1
  · intro i; fin_cases i <;>
      simp [advI, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> simp <;> omega
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_cells (G W A Δ N : Nat) (hW8 : 8 * W ≤ 4096) (hNΔ : N ≤ Δ) (hΔ : 1 ≤ Δ)
    (hA : A + Δ + N ≤ 288) (hG : G + 4 * W + 3 < 2 ^ 30)
    (dec : GroupsDecoded G W)
    (dA : (fastCode (G + 4 * W)).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x9)))
    (dB : (fastCode (G + 4 * W + 1)).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x9)))
    (off : BitVec 13)
    (dC : (fastCode (G + 4 * W + 2)).bind decodeInstruction = some (.base (.BNE .x5 .x8 off)))
    (hoff : BitVec.ofNat 64 (4096 + 4 * (G + 4 * W + 2)) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * G)) :
    ∀ (cnt c0 : Nat) (s : State), c0 + cnt = N → 0 < cnt →
      s.pc = BitVec.ofNat 64 (4096 + 4 * G) →
      s.getReg .x5 = workSlot (A + c0) → s.getReg .x6 = workSlot (A + Δ + c0) →
      s.getReg .x8 = workSlot (A + N) → s.getReg .x9 = 4096#64 →
      ∃ f, Runs Program.image s f (cnt * (4 * W + 3)) (cnt * (4 * W + 3)) ∧
        f.pc = BitVec.ofNat 64 (4096 + 4 * (G + 4 * W + 3)) ∧
        (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x11 → f.getReg reg = s.getReg reg) ∧
        (∀ c, c0 ≤ c → c < N → Swapped s f (A + c) (A + Δ + c) W) ∧
        (∀ address, (∀ c, c0 ≤ c → c < N → ∀ i < W, address ≠ wordAddress (workSlot (A + c)) (8 * i) ∧
            address ≠ wordAddress (workSlot (A + Δ + c)) (8 * i)) → f.getMem address = s.getMem address) := by
  intro cnt
  induction cnt with
  | zero => intro c0 s h0 h; omega
  | succ cnt ih =>
    intro c0 s total _ pc r5 r6 r8 r9
    obtain ⟨s1, run1, pc1, reg1, swap1, frame1⟩ :=
      run_groups G W (A + c0) (A + Δ + c0) (by omega) (by omega) (by omega) (by omega) (by omega) dec s pc
        r5 r6 W le_rfl
    have runA := run_adv s1 (G + 4 * W) (by omega) pc1 dA dB
    have fA := adv_fields s1
    let s2 := adv s1
    have x5' : s2.getReg .x5 = workSlot (A + (c0 + 1)) := by
      rw [fA.2.1, reg1 .x5 (by decide) (by decide), r5, reg1 .x9 (by decide) (by decide), r9, workSlot_succ]; rfl
    have x6' : s2.getReg .x6 = workSlot (A + Δ + (c0 + 1)) := by
      rw [fA.2.2.1, reg1 .x6 (by decide) (by decide), r6, reg1 .x9 (by decide) (by decide), r9, workSlot_succ]; rfl
    have x8' : s2.getReg .x8 = workSlot (A + N) := by
      rw [fA.2.2.2.1 .x8 (by decide) (by decide), reg1 .x8 (by decide) (by decide), r8]
    have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * (G + 4 * W + 2)) := by
      rw [fA.1, pc1]; bv_omega
    have reg2 : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x11 → s2.getReg reg = s.getReg reg := by
      intro reg a b c d; rw [fA.2.2.2.1 reg a b, reg1 reg c d]
    have mem2 : ∀ address, s2.getMem address = s1.getMem address := fA.2.2.2.2
    have cellNe : ∀ c c' i j, c < N → c' < N → i < W → j < W → (c ≠ c' ∨ i ≠ j) →
        wordAddress (workSlot (A + c)) (8 * i) ≠ wordAddress (workSlot (A + c')) (8 * j) ∧
        wordAddress (workSlot (A + Δ + c)) (8 * i) ≠ wordAddress (workSlot (A + Δ + c')) (8 * j) := by
      intro c c' i j hc hc' hi hj h
      exact ⟨slot_word_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
        slot_word_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    have crossNe : ∀ c c' i j, c < N → c' < N → i < W → j < W →
        wordAddress (workSlot (A + c)) (8 * i) ≠ wordAddress (workSlot (A + Δ + c')) (8 * j) := by
      intro c c' i j hc hc' hi hj
      exact slot_word_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases last : cnt = 0
    · subst last
      have run3 := run_bne_fall s2 (G + 4 * W + 2) .x5 .x8 off pc2 (by omega) dC (by
        rw [x5', x8', show c0 + 1 = N by omega])
      have run := (run1.thenDo runA).thenDo run3
      rw [show 4 * W + 2 + 1 = (0 + 1) * (4 * W + 3) by ring] at run
      refine ⟨_, run, ?_, ?_, ?_, ?_⟩
      · rw [pc_set]
      · intro reg a b c d; rw [reg_pc, reg2 reg a b c d]
      · intro c h1 h2 i hi
        have hc : c = c0 := by omega
        subst hc
        rw [mem_pc, mem_pc, mem2, mem2]; exact swap1 i hi
      · intro address outside
        rw [mem_pc, mem2, frame1 address (fun i hi => outside c0 le_rfl (by omega) i hi)]
    · have run3 := run_bne_taken s2 (G + 4 * W + 2) .x5 .x8 off pc2 (by omega) dC (by
        rw [x5', x8']; exact workSlot_ne _ _ (by omega) (by omega) (by omega))
      let s3 := s2.setPC (s2.pc + signExtend13 off)
      have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * G) := by
        show s2.pc + _ = _; rw [pc2, hoff]
      obtain ⟨f, run4, pc4, reg4, swap4, frame4⟩ :=
        ih (c0 + 1) s3 (by omega) (by omega) pc3 (by rw [reg_pc, x5']) (by rw [reg_pc, x6'])
          (by rw [reg_pc, x8']) (by rw [reg_pc, reg2 .x9 (by decide) (by decide) (by decide) (by decide), r9])
      have run := ((run1.thenDo runA).thenDo run3).thenDo run4
      rw [show 4 * W + 2 + 1 + cnt * (4 * W + 3) = (cnt + 1) * (4 * W + 3) by ring] at run
      refine ⟨f, run, pc4, ?_, ?_, ?_⟩
      · intro reg a b c d; rw [reg4 reg a b c d, reg_pc, reg2 reg a b c d]
      · intro c h1 h2 i hi
        by_cases e : c = c0
        · subst e
          obtain ⟨e1, e2⟩ := swap1 i hi
          refine ⟨?_, ?_⟩
          · rw [frame4 _ (fun c' h1' h2' j hj => ⟨(cellNe c c' i j h2 h2' hi hj (Or.inl (by omega))).1,
              crossNe c c' i j h2 h2' hi hj⟩), mem_pc, mem2, e1]
          · rw [frame4 _ (fun c' h1' h2' j hj => ⟨fun h => crossNe c' c j i h2' h2 hj hi h.symm,
              (cellNe c c' i j h2 h2' hi hj (Or.inl (by omega))).2⟩), mem_pc, mem2, e2]
        · obtain ⟨e1, e2⟩ := swap4 c (by omega) h2 i hi
          refine ⟨?_, ?_⟩
          · rw [e1, mem_pc, mem2, frame1 _ (fun j hj => ⟨fun h => crossNe c0 c j i (by omega) h2 hj hi h.symm,
              (cellNe c c0 i j h2 (by omega) hi hj (Or.inl e)).2⟩)]
          · rw [e2, mem_pc, mem2, frame1 _ (fun j hj => ⟨(cellNe c c0 i j h2 (by omega) hi hj (Or.inl e)).1,
              crossNe c c0 i j h2 (by omega) hi hj⟩)]
      · intro address outside
        rw [frame4 address (fun c h1 h2 => outside c (by omega) h2), mem_pc, mem2,
          frame1 address (fun i hi => outside c0 le_rfl (by omega) i hi)]

/-! ### The unrolled coefficient cells (image 4177..4356) -/

/-- Start of the block of coefficient cell `c` (it swaps `c + 4` words). -/
def Gc (c : Nat) : Nat := 4177 + 20 * c + 2 * c * (c - 1)

theorem Gc_succ (c : Nat) : Gc (c + 1) = Gc c + 4 * (c + 4) + 4 := by
  unfold Gc
  cases c with
  | zero => rfl
  | succ c => simp only [Nat.add_sub_cancel]; ring

theorem Gc_le (c : Nat) (hc : c ≤ 5) : Gc c ≤ 4317 := by
  interval_cases c <;> decide

/-- Cycles of the cell blocks `c0, …, c0 + cnt - 1` and the exit jump. -/
def cellRun : Nat → Nat → Nat
  | _, 0 => 1
  | c, n + 1 => 4 * c + 19 + cellRun (c + 1) n

theorem cellRun_le (N : Nat) (hN : N ≤ 6) (h : 0 < N) : cellRun 0 N ≤ 1 + 19 * N + 2 * N * (N - 1) := by
  interval_cases N <;> decide

theorem decU (c : Nat) (hc : c ≤ 5) : GroupsDecoded (Gc c) (c + 4) ∧
    (fastCode (Gc c + 4 * (c + 4))).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x9)) ∧
    (fastCode (Gc c + 4 * (c + 4) + 1)).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x9)) ∧
    (fastCode (Gc c + 4 * (c + 4) + 2)).bind decodeInstruction = some (.base (.BNE .x5 .x8 8)) ∧
    ∃ off, (fastCode (Gc c + 4 * (c + 4) + 3)).bind decodeInstruction = some (.base (.JAL .x0 off)) ∧
      BitVec.ofNat 64 (4096 + 4 * (Gc c + 4 * (c + 4) + 3)) + signExtend21 off = BitVec.ofNat 64 (4096 + 4 * 2342) := by
  interval_cases c <;>
    exact ⟨fun i hi => by interval_cases i <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, _, rfl, by decide⟩

theorem run_cellsU (A Δ N : Nat) (hN : N ≤ 6) (hNΔ : N ≤ Δ) (hΔ : 1 ≤ Δ) (hA : A + Δ + N ≤ 288) :
    ∀ (cnt c0 : Nat) (s : State), c0 + cnt = N → 0 < cnt →
      s.pc = BitVec.ofNat 64 (4096 + 4 * Gc c0) →
      s.getReg .x5 = workSlot (A + c0) → s.getReg .x6 = workSlot (A + Δ + c0) →
      s.getReg .x8 = workSlot (A + N) → s.getReg .x9 = 4096#64 →
      ∃ f, Runs Program.image s f (cellRun c0 cnt) (cellRun c0 cnt) ∧
        f.pc = BitVec.ofNat 64 (4096 + 4 * 2342) ∧
        (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x11 → f.getReg reg = s.getReg reg) ∧
        (∀ c, c0 ≤ c → c < N → Swapped s f (A + c) (A + Δ + c) (c + 4)) ∧
        (∀ address, (∀ c, c0 ≤ c → c < N → ∀ i < c + 4, address ≠ wordAddress (workSlot (A + c)) (8 * i) ∧
            address ≠ wordAddress (workSlot (A + Δ + c)) (8 * i)) → f.getMem address = s.getMem address) := by
  intro cnt
  induction cnt with
  | zero => intro c0 s h0 h; omega
  | succ cnt ih =>
    intro c0 s total _ pc r5 r6 r8 r9
    have hc0 : c0 ≤ 5 := by omega
    obtain ⟨dec, dA, dB, dC, off, dJ, hJ⟩ := decU c0 hc0
    have hG := Gc_le c0 hc0
    obtain ⟨s1, run1, pc1, reg1, swap1, frame1⟩ :=
      run_groups (Gc c0) (c0 + 4) (A + c0) (A + Δ + c0) (by omega) (by omega) (by omega) (by omega) (by omega)
        dec s pc r5 r6 (c0 + 4) le_rfl
    have runA := run_adv s1 (Gc c0 + 4 * (c0 + 4)) (by omega) pc1 dA dB
    have fA := adv_fields s1
    let s2 := adv s1
    have x5' : s2.getReg .x5 = workSlot (A + (c0 + 1)) := by
      rw [fA.2.1, reg1 .x5 (by decide) (by decide), r5, reg1 .x9 (by decide) (by decide), r9, workSlot_succ]; rfl
    have x6' : s2.getReg .x6 = workSlot (A + Δ + (c0 + 1)) := by
      rw [fA.2.2.1, reg1 .x6 (by decide) (by decide), r6, reg1 .x9 (by decide) (by decide), r9, workSlot_succ]; rfl
    have x8' : s2.getReg .x8 = workSlot (A + N) := by
      rw [fA.2.2.2.1 .x8 (by decide) (by decide), reg1 .x8 (by decide) (by decide), r8]
    have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * (Gc c0 + 4 * (c0 + 4) + 2)) := by
      rw [fA.1, pc1]; bv_omega
    have reg2 : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x11 → s2.getReg reg = s.getReg reg := by
      intro reg a b c d; rw [fA.2.2.2.1 reg a b, reg1 reg c d]
    have mem2 : ∀ address, s2.getMem address = s1.getMem address := fA.2.2.2.2
    have cellNe : ∀ c c' i j, c < N → c' < N → i < 9 → j < 9 → (c ≠ c' ∨ i ≠ j) →
        wordAddress (workSlot (A + c)) (8 * i) ≠ wordAddress (workSlot (A + c')) (8 * j) ∧
        wordAddress (workSlot (A + Δ + c)) (8 * i) ≠ wordAddress (workSlot (A + Δ + c')) (8 * j) := by
      intro c c' i j hc hc' hi hj h
      exact ⟨slot_word_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
        slot_word_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    have crossNe : ∀ c c' i j, c < N → c' < N → i < 9 → j < 9 →
        wordAddress (workSlot (A + c)) (8 * i) ≠ wordAddress (workSlot (A + Δ + c')) (8 * j) := by
      intro c c' i j hc hc' hi hj
      exact slot_word_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases last : cnt = 0
    · subst last
      have run3 := run_bne_fall s2 (Gc c0 + 4 * (c0 + 4) + 2) .x5 .x8 8 pc2 (by omega) dC (by
        rw [x5', x8', show c0 + 1 = N by omega])
      let s3 := s2.setPC (BitVec.ofNat 64 (4096 + 4 * (Gc c0 + 4 * (c0 + 4) + 2 + 1)))
      have runJ := run_jal0' s3 (Gc c0 + 4 * (c0 + 4) + 3) off (by rw [pc_set]) (by omega) dJ
      have run := ((run1.thenDo runA).thenDo run3).thenDo runJ
      rw [show 4 * (c0 + 4) + 2 + 1 + 1 = cellRun c0 (0 + 1) by simp [cellRun]; ring] at run
      refine ⟨_, run, ?_, ?_, ?_, ?_⟩
      · rw [jal0_pc', pc_set, ← hJ]
      · intro reg a b c d; rw [jal0_regs', reg_pc, reg2 reg a b c d]
      · intro c h1 h2 i hi
        have hc : c = c0 := by omega
        subst hc
        rw [jal0_mem', jal0_mem', mem_pc, mem_pc, mem2, mem2]; exact swap1 i hi
      · intro address outside
        rw [jal0_mem', mem_pc, mem2, frame1 address (fun i hi => outside c0 le_rfl (by omega) i hi)]
    · have run3 := run_bne_taken s2 (Gc c0 + 4 * (c0 + 4) + 2) .x5 .x8 8 pc2 (by omega) dC (by
        rw [x5', x8']; exact workSlot_ne _ _ (by omega) (by omega) (by omega))
      let s3 := s2.setPC (s2.pc + signExtend13 8)
      have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * Gc (c0 + 1)) := by
        show s2.pc + _ = _
        rw [pc2, Gc_succ, show signExtend13 (8 : BitVec 13) = 8#64 by decide]
        bv_omega
      obtain ⟨f, run4, pc4, reg4, swap4, frame4⟩ :=
        ih (c0 + 1) s3 (by omega) (by omega) pc3 (by rw [reg_pc, x5']) (by rw [reg_pc, x6'])
          (by rw [reg_pc, x8']) (by rw [reg_pc, reg2 .x9 (by decide) (by decide) (by decide) (by decide), r9])
      have run := ((run1.thenDo runA).thenDo run3).thenDo run4
      rw [show 4 * (c0 + 4) + 2 + 1 + cellRun (c0 + 1) cnt = cellRun c0 (cnt + 1) by simp [cellRun]; ring] at run
      refine ⟨f, run, pc4, ?_, ?_, ?_⟩
      · intro reg a b c d; rw [reg4 reg a b c d, reg_pc, reg2 reg a b c d]
      · intro c h1 h2 i hi
        by_cases e : c = c0
        · subst e
          obtain ⟨e1, e2⟩ := swap1 i hi
          refine ⟨?_, ?_⟩
          · rw [frame4 _ (fun c' h1' h2' j hj => ⟨(cellNe c c' i j h2 h2' (by omega) (by omega) (Or.inl (by omega))).1,
              crossNe c c' i j h2 h2' (by omega) (by omega)⟩), mem_pc, mem2, e1]
          · rw [frame4 _ (fun c' h1' h2' j hj => ⟨fun h => crossNe c' c j i h2' h2 (by omega) (by omega) h.symm,
              (cellNe c c' i j h2 h2' (by omega) (by omega) (Or.inl (by omega))).2⟩), mem_pc, mem2, e2]
        · obtain ⟨e1, e2⟩ := swap4 c (by omega) h2 i hi
          refine ⟨?_, ?_⟩
          · rw [e1, mem_pc, mem2, frame1 _ (fun j hj => ⟨fun h => crossNe c0 c j i (by omega) h2 (by omega) (by omega) h.symm,
              (cellNe c c0 i j h2 (by omega) (by omega) (by omega) (Or.inl e)).2⟩)]
          · rw [e2, mem_pc, mem2, frame1 _ (fun j hj => ⟨(cellNe c c0 i j h2 (by omega) (by omega) (by omega) (Or.inl e)).1,
              crossNe c c0 i j h2 (by omega) (by omega) (by omega)⟩)]
      · intro address outside
        rw [frame4 address (fun c h1 h2 => outside c (by omega) h2), mem_pc, mem2,
          frame1 address (fun i hi => outside c0 le_rfl (by omega) i hi)]

/-! ### Moving a stored integer with its words -/

theorem storesInt_move (s0 s1 : State) (X Y : Nat) (v : Int) (bits W : Nat)
    (hW : bits / 32 + 3 ≤ W) (st : StoresInt s0 (workSlot X) v) (small : v.natAbs ≤ 2 ^ bits)
    (eq : ∀ i < W, s1.getMem (wordAddress (workSlot Y) (8 * i)) = s0.getMem (wordAddress (workSlot X) (8 * i))) :
    StoresInt s1 (workSlot Y) v := by
  obtain ⟨neg, digits, stored, value⟩ := st
  have len := LimbCapacity.stored_length_le s0 _ neg digits bits stored (by rw [value]; exact small)
  refine ⟨neg, digits, ⟨?_, ?_, stored.2.2.1, stored.2.2.2.1, stored.2.2.2.2.1, stored.2.2.2.2.2.1, ?_⟩, value⟩
  · have h := eq 0 (by omega)
    simp only [Nat.mul_zero, wordAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h
    rw [h]; exact stored.1
  · have h := eq 1 (by omega)
    exact h.trans stored.2.1
  · intro i
    have h := eq (i.val + 2) (by have := i.isLt; omega)
    have e : ∀ Z, wordAddress (workSlot Z) (8 * (i.val + 2)) = limbAddress (workSlot Z) i.val := by
      intro Z; unfold wordAddress limbAddress; congr 2; ring
    rw [e, e] at h
    exact h.trans (stored.2.2.2.2.2.2 i)

theorem shadow_move (s0 s1 : State) (X Y : Nat) (v : Int) (W : Nat)
    (hW : 1 ≤ W) (st : s0.getMem (workSlot X) = BitVec.ofInt 64 v)
    (eq : ∀ i < W, s1.getMem (wordAddress (workSlot Y) (8 * i)) = s0.getMem (wordAddress (workSlot X) (8 * i))) :
    s1.getMem (workSlot Y) = BitVec.ofInt 64 v := by
  have h := eq 0 (by omega)
  simp only [Nat.mul_zero, wordAddress, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h
  rw [h]; exact st

/-! ### Straight-line segments -/

theorem lui256 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (256 : BitVec 20) <<< 12) = 1048576#64 := by decide
theorem lui8 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (8 : BitVec 20) <<< 12) = 32768#64 := by decide
theorem lui1 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (1 : BitVec 20) <<< 12) = 4096#64 := by decide

theorem row_calc (j base : Nat) (hj : j < 8) (hb : base + 8 * j + 8 < 288) :
    (BitVec.ofNat 64 j <<< (15 : BitVec 6).toNat) + BitVec.ofNat 64 (1048576 + 4096 * base) =
      workSlot (base + 8 * j) := by
  apply BitVec.eq_of_toNat_eq
  rw [workSlot_toNat _ (by omega)]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show (15 : BitVec 6).toNat = 15 from rfl, Nat.shiftLeft_eq]
  norm_num
  omega

theorem slot_add (i d : Nat) (h : i + d < 288) :
    workSlot i + BitVec.ofNat 64 (4096 * d) = workSlot (i + d) := by
  show BitVec.ofNat 64 _ + BitVec.ofNat 64 _ = BitVec.ofNat 64 _
  rw [BitVec.ofNat_add_ofNat]; congr 1; unfold Program.basisBase; ring

theorem end_calc (j i : Nat) (hj : j ≤ 8) (h : i + j < 288) :
    (BitVec.ofNat 64 j <<< (12 : BitVec 6).toNat) + workSlot i = workSlot (i + j) := by
  apply BitVec.eq_of_toNat_eq
  rw [workSlot_toNat _ (by omega), BitVec.toNat_add, workSlot_toNat _ (by omega)]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show (12 : BitVec 6).toNat = 12 from rfl, Nat.shiftLeft_eq]
  norm_num
  omega

def setupBI : List Instr :=
  [.SLLI .x5 .x20 15, .LUI .x6 256, .ADD .x5 .x5 .x6, .LUI .x7 8, .ADD .x6 .x5 .x7,
   .SLLI .x8 .x18 12, .ADD .x8 .x8 .x5, .LUI .x9 1]
def setupB (state : State) : State := setupBI.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem setupB_fields (state : State) (n k : Nat) (hk : 0 < k) (hk8 : k < 8) (hn : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2273))
    (r20 : state.getReg .x20 = BitVec.ofNat 64 (k - 1)) (r18 : state.getReg .x18 = BitVec.ofNat 64 n) :
    (setupB state).pc = BitVec.ofNat 64 (4096 + 4 * 2281) ∧
    (setupB state).getReg .x5 = workSlot (8 * (k - 1) + 0) ∧
    (setupB state).getReg .x6 = workSlot (8 * (k - 1) + 8 + 0) ∧
    (setupB state).getReg .x7 = 32768#64 ∧
    (setupB state).getReg .x8 = workSlot (8 * (k - 1) + n) ∧
    (setupB state).getReg .x9 = 4096#64 ∧
    (∀ address, (setupB state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      (setupB state).getReg reg = state.getReg reg) := by
  have c5 := row_calc (k - 1) 0 (by omega) (by omega)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at c5
  have c6 : workSlot (8 * (k - 1)) + 32768#64 = workSlot (8 * (k - 1) + 8) := slot_add _ 8 (by omega)
  have c8 := end_calc n (8 * (k - 1)) hn (by omega)
  simp only [setupB, setupBI, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc, reg_set,
    mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r20, r18, lui256, lui8, lui1,
    show (1048576#64 : BitVec 64) = BitVec.ofNat 64 1048576 from rfl, c5, c6, c8, Nat.add_zero]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg a b c d e; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_setupB (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2273)) :
    Runs Program.image state (setupB state) 8 8 := by
  apply run_path setupBI [2273, 2274, 2275, 2276, 2277, 2278, 2279, 2280] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [setupBI, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem lui320' : BitVec.signExtend 64 (BitVec.zeroExtend 32 (320 : BitVec 20) <<< 12) = 1310720#64 := by decide

def setupCI : List Instr :=
  [.SLLI .x5 .x20 15, .LUI .x6 320, .ADD .x5 .x5 .x6, .ADD .x6 .x5 .x7, .SLLI .x8 .x20 12, .ADD .x8 .x8 .x5]
def setupC (state : State) : State := setupCI.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem setupC_fields (state : State) (k : Nat) (hk : 0 < k) (hk8 : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2297))
    (r20 : state.getReg .x20 = BitVec.ofNat 64 (k - 1)) (r7 : state.getReg .x7 = 32768#64) :
    (setupC state).pc = BitVec.ofNat 64 (4096 + 4 * 2303) ∧
    (setupC state).getReg .x5 = workSlot (64 + 8 * (k - 1) + 0) ∧
    (setupC state).getReg .x6 = workSlot (64 + 8 * (k - 1) + 8 + 0) ∧
    (setupC state).getReg .x8 = workSlot (64 + 8 * (k - 1) + (k - 1)) ∧
    (∀ address, (setupC state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → (setupC state).getReg reg = state.getReg reg) := by
  have c5 := row_calc (k - 1) 64 (by omega) (by omega)
  have c6 : workSlot (64 + 8 * (k - 1)) + 32768#64 = workSlot (64 + 8 * (k - 1) + 8) := slot_add _ 8 (by omega)
  have c8 := end_calc (k - 1) (64 + 8 * (k - 1)) (by omega) (by omega)
  simp only [setupC, setupCI, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc, reg_set,
    mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r20, r7, lui320',
    show (1310720#64 : BitVec 64) = BitVec.ofNat 64 (1048576 + 4096 * 64) from rfl, c5, c6, c8, Nat.add_zero]
  refine ⟨by bv_omega, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg a b c; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_setupC (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2297)) :
    Runs Program.image state (setupC state) 6 6 := by
  apply run_path setupCI [2297, 2298, 2299, 2300, 2301, 2302] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [setupCI, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem decB : GroupsDecoded 2281 1 := by
  intro i hi; interval_cases i <;> exact ⟨by decide, rfl, rfl, rfl, rfl⟩


/-! ### Exit (2342, 2343) -/

def finI : List Instr := [.ADDI .x21 .x20 0, .JAL .x0 (BitVec.ofInt 21 (-7704))]
def fin (state : State) : State := finI.foldl execInstrBr state

theorem fin_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2342)) :
    (fin state).pc = BitVec.ofNat 64 (4096 + 4 * 417) ∧
    (fin state).getReg .x21 = state.getReg .x20 ∧
    (∀ address, (fin state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x21 → (fin state).getReg reg = state.getReg reg) := by
  simp only [fin, finI, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc, reg_set,
    mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, BitVec.add_zero]
  refine ⟨by decide, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h; cases reg <;> simp_all [reg_zero]

theorem run_fin (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2342)) :
    Runs Program.image state (fin state) 2 2 := by
  apply run_path finI [2342, 2343] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [finI, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### The whole exchange -/

def Keep (start finish : State) : Prop :=
  ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 →
    finish.getReg reg = start.getReg reg

/-- Cells exchanged by the block. -/
def BasisCell (k n slot : Nat) : Prop := ∃ c < n, slot = 8 * (k - 1) + c ∨ slot = 8 * (k - 1) + 8 + c
def PrefixCell (k slot : Nat) : Prop := ∃ c < k - 1, slot = 64 + 8 * (k - 1) + c ∨ slot = 64 + 8 * (k - 1) + 8 + c

theorem run_middle (state : State) (n k : Nat) (positive : 0 < k) (hk : k < n) (hn : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2273))
    (r20 : state.getReg .x20 = BitVec.ofNat 64 (k - 1)) (r18 : state.getReg .x18 = BitVec.ofNat 64 n) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 16 + 7 * n + 21 * (k - 1) + 2 * (k - 1) * (k - 2) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 2342) ∧ Keep state finish ∧
      (∀ c < n, Swapped state finish (8 * (k - 1) + c) (8 * (k - 1) + 8 + c) 1) ∧
      (∀ c < k - 1, Swapped state finish (64 + 8 * (k - 1) + c) (64 + 8 * (k - 1) + 8 + c) (c + 4)) ∧
      (∀ address,
        (∀ c < n, ∀ i < 1, address ≠ wordAddress (workSlot (8 * (k - 1) + c)) (8 * i) ∧
          address ≠ wordAddress (workSlot (8 * (k - 1) + 8 + c)) (8 * i)) →
        (∀ c < k - 1, ∀ i < c + 4, address ≠ wordAddress (workSlot (64 + 8 * (k - 1) + c)) (8 * i) ∧
          address ≠ wordAddress (workSlot (64 + 8 * (k - 1) + 8 + c)) (8 * i)) →
        finish.getMem address = state.getMem address) := by
  have fB := setupB_fields state n k positive (by omega) hn pc r20 r18
  have runB := run_setupB state pc
  let s2 := setupB state
  obtain ⟨s3a, run3a, pc3a, reg3a, swap3a, frame3a⟩ :=
    run_cells 2281 1 (8 * (k - 1)) 8 n (by norm_num) hn (by norm_num) (by omega) (by norm_num) decB rfl rfl
      (BitVec.ofInt 13 (-24)) rfl (by decide) n 0 s2 (by omega) (by omega) fB.1 fB.2.1 fB.2.2.1 fB.2.2.2.2.1
      fB.2.2.2.2.2.1
  have pcb : (BitVec.ofNat 64 (4096 + 4 * (2281 + 4 * 1 + 3)) : BitVec 64) = BitVec.ofNat 64 (4096 + 4 * 2288) := rfl
  rw [pcb] at pc3a
  have runJ := run_jal0' s3a 2288 (BitVec.ofInt 21 32) pc3a (by decide) rfl
  let s3 := execInstrBr s3a (.JAL .x0 (BitVec.ofInt 21 32))
  have run3 : Runs Program.image s2 s3 _ _ := run3a.thenDo runJ
  have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 2296) := by rw [jal0_pc', pc3a]; decide
  have reg3 : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x11 → s3.getReg reg = s2.getReg reg :=
    fun reg a b c d => by rw [jal0_regs']; exact reg3a reg a b c d
  have swap3 := swap3a
  have frame3 : ∀ address, (∀ c, 0 ≤ c → c < n → ∀ i < 1, address ≠ wordAddress (workSlot (8 * (k - 1) + c)) (8 * i) ∧
      address ≠ wordAddress (workSlot (8 * (k - 1) + 8 + c)) (8 * i)) → s3.getMem address = s2.getMem address :=
    fun address h => by rw [jal0_mem']; exact frame3a address h
  have keep3 : Keep state s3 := by
    intro reg a b c d e f g; rw [reg3 reg a b f g, fB.2.2.2.2.2.2.2 reg a b c d e]
  have x20_3 : s3.getReg .x20 = BitVec.ofNat 64 (k - 1) := by
    rw [keep3 .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r20]
  have x7_3 : s3.getReg .x7 = 32768#64 := by
    rw [reg3 .x7 (by decide) (by decide) (by decide) (by decide), fB.2.2.2.1]
  have basisSwap : ∀ c < n, Swapped state s3 (8 * (k - 1) + c) (8 * (k - 1) + 8 + c) 1 := by
    intro c hc i hi
    have := swap3 c (by omega) hc i hi
    rw [fB.2.2.2.2.2.2.1, fB.2.2.2.2.2.2.1] at this
    show (execInstrBr s3a _).getMem _ = _ ∧ (execInstrBr s3a _).getMem _ = _
    rw [jal0_mem', jal0_mem']
    exact this
  have basisFrame : ∀ address,
      (∀ c < n, ∀ i < 1, address ≠ wordAddress (workSlot (8 * (k - 1) + c)) (8 * i) ∧
        address ≠ wordAddress (workSlot (8 * (k - 1) + 8 + c)) (8 * i)) →
      s3.getMem address = state.getMem address := by
    intro address h
    rw [frame3 address (fun c _ hc => h c hc), fB.2.2.2.2.2.2.1]
  by_cases empty : k - 1 = 0
  · have run4 := run_beq_taken s3 2296 .x20 .x0 184 pc3 (by decide) rfl (by rw [x20_3, empty, reg_zero]; try rfl)
    have run := ((runB.thenDo run3).thenDo run4)
    refine ⟨_, _, run, by rw [empty]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pc_set, pc3]; decide
    · intro reg a b c d e f g; rw [reg_pc, keep3 reg a b c d e f g]
    · intro c hc i hi; rw [mem_pc, mem_pc]; exact basisSwap c hc i hi
    · intro c hc; omega
    · intro address h _; rw [mem_pc]; exact basisFrame address h
  · have run4 := run_beq_fall s3 2296 .x20 .x0 184 pc3 (by decide) rfl (by
      rw [x20_3, reg_zero]; intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact empty (by simpa using this))
    let s4 := s3.setPC (BitVec.ofNat 64 (4096 + 4 * (2296 + 1)))
    have fC := setupC_fields s4 k positive (by omega) (by rw [pc_set]) (by rw [reg_pc, x20_3])
      (by rw [reg_pc, x7_3])
    have runC := run_setupC s4 (by rw [pc_set])
    let s5 := setupC s4
    have runJC := run_jal0' s5 2303 (BitVec.ofInt 21 7496) fC.1 (by decide) rfl
    let s5j := execInstrBr s5 (.JAL .x0 (BitVec.ofInt 21 7496))
    obtain ⟨s6, run6, pc6, reg6, swap6, frame6⟩ :=
      run_cellsU (64 + 8 * (k - 1)) 8 (k - 1) (by omega) (by omega) (by norm_num) (by omega) (k - 1) 0 s5j
        (by omega) (by omega) (by rw [jal0_pc', fC.1]; decide)
        (by rw [jal0_regs']; exact fC.2.1) (by rw [jal0_regs']; exact fC.2.2.1) (by rw [jal0_regs']; exact fC.2.2.2.1)
        (by rw [jal0_regs', fC.2.2.2.2.2 .x9 (by decide) (by decide) (by decide), reg_pc,
          reg3 .x9 (by decide) (by decide) (by decide) (by decide), fB.2.2.2.2.2.1])
    have run := (((((runB.thenDo run3).thenDo run4).thenDo runC).thenDo runJC).thenDo run6)
    have cr : cellRun 0 (k - 1) ≤ 1 + 19 * (k - 1) + 2 * (k - 1) * (k - 2) := by
      have := cellRun_le (k - 1) (by omega) (by omega)
      rwa [show k - 1 - 1 = k - 2 by omega] at this
    have mem46 : ∀ address, s5j.getMem address = s3.getMem address := by
      intro address; rw [jal0_mem', fC.2.2.2.2.1, mem_pc]
    have cross : ∀ c c' i j, c < n → c' < k - 1 → i < 1 → j < c' + 4 →
        (wordAddress (workSlot (8 * (k - 1) + c)) (8 * i) ≠ wordAddress (workSlot (64 + 8 * (k - 1) + c')) (8 * j) ∧
         wordAddress (workSlot (8 * (k - 1) + c)) (8 * i) ≠ wordAddress (workSlot (64 + 8 * (k - 1) + 8 + c')) (8 * j)) ∧
        (wordAddress (workSlot (8 * (k - 1) + 8 + c)) (8 * i) ≠ wordAddress (workSlot (64 + 8 * (k - 1) + c')) (8 * j) ∧
         wordAddress (workSlot (8 * (k - 1) + 8 + c)) (8 * i) ≠ wordAddress (workSlot (64 + 8 * (k - 1) + 8 + c')) (8 * j)) := by
      intro c c' i j hc hc' hi hj
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        exact slot_word_ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    refine ⟨s6, _, run, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pc6]
    · intro reg a b c d e f g
      rw [reg6 reg a b f g, jal0_regs', fC.2.2.2.2.2 reg a b d, reg_pc, keep3 reg a b c d e f g]
    · intro c hc i hi
      obtain ⟨e1, e2⟩ := basisSwap c hc i hi
      refine ⟨?_, ?_⟩
      · rw [frame6 _ (fun c' _ hc' j hj => (cross c c' i j hc hc' hi hj).1), mem46, e1]
      · rw [frame6 _ (fun c' _ hc' j hj => (cross c c' i j hc hc' hi hj).2), mem46, e2]
    · intro c hc i hi
      obtain ⟨e1, e2⟩ := swap6 c (by omega) hc i hi
      refine ⟨?_, ?_⟩
      · rw [e1, mem46, basisFrame _ (fun c' hc' j hj =>
          ⟨fun h => (cross c' c j i hc' hc hj hi).1.2 h.symm, fun h => (cross c' c j i hc' hc hj hi).2.2 h.symm⟩)]
      · rw [e2, mem46, basisFrame _ (fun c' hc' j hj =>
          ⟨fun h => (cross c' c j i hc' hc hj hi).1.1 h.symm, fun h => (cross c' c j i hc' hc hj hi).2.1 h.symm⟩)]
    · intro address hB hC
      rw [frame6 address (fun c _ hc => hC c hc), mem46, basisFrame address hB]

theorem mainRegister_ne (reg : Reg) (main : MainRegister reg) :
    reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x8 ∧ reg ≠ .x9 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
  rcases main with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide

theorem run_swap (state : State) (n k : Nat) (positive : 0 < k) (hk : k < n) (hn : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 360))
    (control : MainLovasz.Control state k) (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (topB botB : ℕ → ℤ)
    (storedB : ∀ c, c < n → state.getMem (workSlot (8 * k + c)) = BitVec.ofInt 64 (topB c) ∧
      state.getMem (workSlot (8 * (k - 1) + c)) = BitVec.ofInt 64 (botB c))
    (smallB : ∀ c, c < n → (topB c).natAbs ≤ 2 ^ 19 ∧ (botB c).natAbs ≤ 2 ^ 19)
    (topC botC : ℕ → ℤ)
    (storedC : ∀ c, c < k - 1 → StoresInt state (workSlot (64 + 8 * k + c)) (topC c) ∧
      StoresInt state (workSlot (64 + 8 * (k - 1) + c)) (botC c))
    (smallC : ∀ c, c < k - 1 → (topC c).natAbs ≤ 2 ^ (35 * c + 34) ∧ (botC c).natAbs ≤ 2 ^ (35 * c + 34)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ 19 + 7 * n + 21 * (k - 1) + 2 * (k - 1) * (k - 2) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 417) ∧
      MainSwapRows.Control finish n k (k - 1) ∧ MainSwapRows.MainExceptColumn state finish ∧
      (∀ c, c < n → finish.getMem (workSlot (8 * k + c)) = BitVec.ofInt 64 (botB c) ∧
        finish.getMem (workSlot (8 * (k - 1) + c)) = BitVec.ofInt 64 (topB c)) ∧
      (∀ c, c < k - 1 → StoresInt finish (workSlot (64 + 8 * k + c)) (botC c) ∧
        StoresInt finish (workSlot (64 + 8 * (k - 1) + c)) (topC c)) ∧
      (∀ slot, slot < 288 → (∀ c, c < n → slot ≠ 8 * k + c ∧ slot ≠ 8 * (k - 1) + c) →
        (∀ c, c < k - 1 → slot ≠ 64 + 8 * k + c ∧ slot ≠ 64 + 8 * (k - 1) + c) →
        SlotMemoryEq state finish (workSlot slot)) := by
  have runJ := run_jal0' state 360 (BitVec.ofInt 21 7652) pc (by decide) rfl
  let s1 := execInstrBr state (.JAL .x0 (BitVec.ofInt 21 7652))
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 2273) := by rw [jal0_pc', pc]; decide
  obtain ⟨s2, steps, run2, budget2, pc2, keep2, swapB, swapC, frame2⟩ :=
    run_middle s1 n k positive hk hn pc1 (by rw [jal0_regs']; exact control.previous)
      (by rw [jal0_regs']; exact dimension)
  have fF := fin_fields s2 pc2
  have runF := run_fin s2 pc2
  let f := fin s2
  have keepAll : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x10 →
      reg ≠ .x11 → reg ≠ .x21 → f.getReg reg = state.getReg reg := by
    intro reg a b c d e g h i
    rw [fF.2.2.2 reg i, keep2 reg a b c d e g h, jal0_regs']
  have main : MainSwapRows.MainExceptColumn state f := by
    intro reg m h21
    obtain ⟨a, b, c, d, e, g, h⟩ := mainRegister_ne reg m
    exact keepAll reg a b c d e g h h21
  have c0 : MainSwapRows.Control state n k (state.getReg .x21).toNat := ⟨control, dimension, by simp⟩
  have x21f : f.getReg .x21 = BitVec.ofNat 64 (k - 1) := by
    rw [fF.2.1, keep2 .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      jal0_regs']; exact control.previous
  have memF : ∀ address, f.getMem address = s2.getMem address := fF.2.2.1
  have mem1 : ∀ address, s1.getMem address = state.getMem address := fun a => jal0_mem' state _ a
  refine ⟨f, _, _, (runJ.thenDo run2).thenDo runF, by omega, fF.1, c0.after_column main x21f, main, ?_, ?_, ?_⟩
  · intro c hc
    have e : 8 * k + c = 8 * (k - 1) + 8 + c := by omega
    refine ⟨?_, ?_⟩
    · rw [e]
      exact shadow_move state f (8 * (k - 1) + c) _ (botB c) 1 (by norm_num) (storedB c hc).2
        (fun i hi => by rw [memF, (swapB c hc i hi).2, mem1])
    · refine shadow_move state f (8 * k + c) _ (topB c) 1 (by norm_num) (storedB c hc).1
        (fun i hi => ?_)
      rw [memF, (swapB c hc i hi).1, mem1, ← e]
  · intro c hc
    have e : 64 + 8 * k + c = 64 + 8 * (k - 1) + 8 + c := by omega
    refine ⟨?_, ?_⟩
    · rw [e]
      exact storesInt_move state f (64 + 8 * (k - 1) + c) _ (botC c) (35 * c + 34) (c + 4) (by omega) (storedC c hc).2
        (smallC c hc).2 (fun i hi => by rw [memF, (swapC c hc i hi).2, mem1])
    · refine storesInt_move state f (64 + 8 * k + c) _ (topC c) (35 * c + 34) (c + 4) (by omega) (storedC c hc).1
        (smallC c hc).1 (fun i hi => ?_)
      rw [memF, (swapC c hc i hi).1, mem1, ← e]
  · intro slot inside hB hC offset ho
    rw [memF, frame2 _ ?_ ?_, mem1]
    · intro c hc i hi
      exact ⟨slot_word_ne _ _ _ _ inside (by omega) ho (by omega) (Or.inl (hB c hc).2),
        slot_word_ne _ _ _ _ inside (by omega) ho (by omega) (Or.inl (by have := (hB c hc).1; omega))⟩
    · intro c hc i hi
      exact ⟨slot_word_ne _ _ _ _ inside (by omega) ho (by omega) (Or.inl (hC c hc).2),
        slot_word_ne _ _ _ _ inside (by omega) ho (by omega) (Or.inl (by have := (hC c hc).1; omega))⟩

end HermiteSVP.RiscvCandidate.SwapFast
