import RiscvCandidate.MainReduceRowControl
import RiscvCandidate.CoefRowCode

/-! Bounded concrete size-reduction loops for a basis row or a coefficient prefix. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Axpy ExactDiv
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem reduceRowWork_ne (coefficients : Bool) (row col otherRow otherCol : Nat)
    (hc : col < 8) (ho : otherCol < 8)
    (different : row ≠ otherRow ∨ col ≠ otherCol) :
    reduceRowWork coefficients row col ≠ reduceRowWork coefficients otherRow otherCol := by
  unfold reduceRowWork
  rcases different with different | different <;> omega

def RowMemory (start finish : State) (coefficients : Bool) (k limit : Nat) : Prop :=
  ∀ index, index < 288 → index ≠ 259 → index ≠ 260 →
    (∀ col, col < limit → index ≠ reduceRowWork coefficients k col) →
    SlotMemoryEq start finish (workSlot index)
def RowRegisters (start finish : State) : Prop :=
  ∀ reg, MainRegister reg → reg ≠ .x21 → finish.getReg reg = start.getReg reg
structure ReduceRowProgress (start finish : State) (coefficients : Bool) (k j limit count : Nat)
    (quotient : Int) (source target : Nat → Int) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * (if count < limit then
    reduceRowIndex coefficients .multiply else reduceRowTailIndex coefficients+2))
  counter : finish.getReg .x21 = BitVec.ofNat 64 count
  quotientStored : StoresInt finish (temporarySlot 16) quotient
  sourceStored : ∀ col, col < limit → StoresInt finish (reduceRowSlot coefficients j col) (source col)
  targetStored : ∀ col, col < limit → StoresInt finish (reduceRowSlot coefficients k col)
    (if col < count then target col-quotient*source col else target col)
  registers : RowRegisters start finish
  memory : RowMemory start finish coefficients k limit

/-! ### The fused coefficient-row loop (`CoefRowCode`) -/

structure CoefRowInv (start cur : State) (k j count : Nat) (quotient : Int)
    (source target : Nat → Int) : Prop where
  pc : cur.pc = BitVec.ofNat 64 (4096 + 4 * (if count < j then 268 else 286))
  counter : cur.getReg .x21 = BitVec.ofNat 64 count
  base : cur.getReg .x10 = workSlot (64 + 8 * k + count)
  qWord : cur.getMem (workSlot 259) = BitVec.ofInt 64 quotient
  quotientStored : StoresInt cur (temporarySlot 16) quotient
  sourceStored : ∀ col, col < j → StoresInt cur (reduceRowSlot true j col) (source col)
  targetStored : ∀ col, col < j → StoresInt cur (reduceRowSlot true k col)
    (if col < count then target col - quotient * source col else target col)
  registers : RowRegisters start cur
  memory : RowMemory start cur true k j

theorem coefSlot_work (row col : Nat) : reduceRowSlot true row col = workSlot (64 + 8 * row + col) := by
  rw [reduceRowSlot_work]; simp [reduceRowWork]

theorem coefRow_start (state : State) (k j : Nat) (quotient : Int) (source target : Nat → Int)
    (positive : 0 < j) (hk : k < 8) (hj : j < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 242))
    (counter : state.getReg .x21 = 0#64)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (qStored : StoresInt state (temporarySlot 16) quotient)
    (qBound : quotient.natAbs ≤ 2^29)
    (sourceStored : ∀ col, col < j → StoresInt state (reduceRowSlot true j col) (source col))
    (targetStored : ∀ col, col < j → StoresInt state (reduceRowSlot true k col) (target col)) :
    Runs Program.image state (cproEnd state) 15 15 ∧
      CoefRowInv state (cproEnd state) k j 0 quotient source target := by
  obtain ⟨pP, x10P, memP, regsP⟩ := cproEnd_fields state k hk pc rk
  have frame : ∀ index, index < 288 → index ≠ 259 → SlotMemoryEq state (cproEnd state) (workSlot index) := by
    intro index hi ne offset ho
    rw [memP, if_neg]
    have := ws_ne index 259 offset 0 hi (by decide) ho (by decide) ne
    rwa [wordAddress_zero] at this
  have q272 : StoresInt state (workSlot 272) quotient := by
    simpa only [temporarySlot_work] using qStored
  refine ⟨run_cpro state pc, ?_⟩
  refine ⟨by simpa only [positive, ite_true] using pP, ?_, by simpa using x10P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regsP .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), counter]
  · rw [memP, if_pos rfl]
    obtain ⟨qn, qd, qS, qv⟩ := q272
    have qlen : qd.length ≤ 1 := by
      have := Axpy.stores_length qS 29 (by rw [qv]; exact qBound); simpa using this
    rw [shortWord_value qS qlen, qv]
  · rw [temporarySlot_work]; exact q272.frame (frame 272 (by decide) (by decide))
  · intro col hc
    rw [coefSlot_work]
    exact (by simpa only [coefSlot_work] using sourceStored col hc : StoresInt state _ _).frame
      (frame _ (by omega) (by omega))
  · intro col hc
    rw [coefSlot_work]
    simp only [Nat.not_lt_zero, ite_false]
    exact (by simpa only [coefSlot_work] using targetStored col hc : StoresInt state _ _).frame
      (frame _ (by omega) (by omega))
  · intro reg main _
    apply regsP <;> rintro rfl <;> simp [MainRegister] at main
  · intro index hi n259 _ _
    exact frame index hi n259

theorem coefRow_step (start cur : State) (k j count : Nat) (quotient : Int) (source target : Nat → Int)
    (inv : CoefRowInv start cur k j count quotient source target)
    (before : count < j) (hj8 : j < 8) (hk : k < 8) (different : j ≠ k)
    (rk : start.getReg .x19 = BitVec.ofNat 64 k) (rj : start.getReg .x20 = BitVec.ofNat 64 j)
    (qBound : quotient.natAbs ≤ 2^29)
    (sourceBound : ∀ col, col < j → (source col).natAbs ≤ 2^coordinateSourceBits true col)
    (targetBound : ∀ col, col < j → (target col).natAbs ≤ 2^coordinateUpdateBits true col) :
    ∃ finish steps cycles, Runs Program.image cur finish steps cycles ∧
      cycles ≤ 60 + 25 * (coordinateUpdateBits true count / 32 + 1) ∧
      CoefRowInv start finish k j (count+1) quotient source target := by
  have hc : count < 8 := by omega
  have pc0 : cur.pc = BitVec.ofNat 64 (4096 + 4 * 268) := by
    simpa only [before, ite_true] using inv.pc
  have ck : cur.getReg .x19 = BitVec.ofNat 64 k :=
    (inv.registers .x19 (by simp [MainRegister]) (by decide)).trans rk
  have cj : cur.getReg .x20 = BitVec.ofNat 64 j :=
    (inv.registers .x20 (by simp [MainRegister]) (by decide)).trans rj
  have hT : 64 + 8 * k + count < 288 := by omega
  have hS : 64 + 8 * j + count < 288 := by omega
  have TS : 64 + 8 * k + count ≠ 64 + 8 * j + count := by omega
  obtain ⟨tn, td, tS, tv⟩ := inv.targetStored count before
  obtain ⟨sn, sd, sS, sv⟩ := inv.sourceStored count before
  rw [coefSlot_work] at tS sS
  simp only [lt_irrefl, ite_false] at tv
  have fB := cbodyEnd_fields cur k j count quotient tn sn td.length sd.length hk hj8 hc pc0 inv.base ck cj
    inv.qWord (by rw [tS.1, bitWord_eq]) (by rw [sS.1, bitWord_eq]) tS.2.1 sS.2.1
  have runB := run_cbody cur k j count hk hj8 hc pc0 inv.base ck cj
  obtain ⟨pB, x11B, x5B, x9B, x12B, x13B, x1B, memB, regsB⟩ := fB
  have bitsv : coordinateUpdateBits true count = 35 * count + 62 := by simp [coordinateUpdateBits]
  have lenT : td.length ≤ coordinateUpdateBits true count / 32 + 1 :=
    Axpy.stores_length tS _ (by rw [tv]; exact targetBound count before)
  have lenS : sd.length ≤ coordinateUpdateBits true count / 32 + 1 :=
    Axpy.stores_length sS _ (by
      rw [sv]; exact (sourceBound count before).trans (Nat.pow_le_pow_right (by norm_num)
        (by simp [coordinateSourceBits, coordinateUpdateBits])))
  have x10B : (cbodyEnd cur).getReg .x10 = workSlot (64 + 8 * k + count) := by
    rw [regsB .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), inv.base]
  obtain ⟨fin, st, cy, run, cost, stored, fpc, keep, frame⟩ :=
    run_axpyFrom (cbodyEnd cur) (64 + 8 * k + count) (64 + 8 * j + count) tn sn td sd quotient
      (coordinateUpdateBits true count / 32 + 1) hT hS TS pB x10B x11B x9B x5B x12B x13B
      (stores_of_mem memB tS) (stores_of_mem memB sS) (qBound.trans (by norm_num)) (by omega)
      (by rw [bitsv]; omega) lenT lenS
  have pcF : fin.pc = BitVec.ofNat 64 (4096 + 4 * 282) := by rw [fpc, x1B]; decide
  have mainF : ∀ reg, MainRegister reg → fin.getReg reg = cur.getReg reg := by
    intro reg main
    rw [keep reg (Or.inl main)]
    apply regsB <;> rintro rfl <;> simp [MainRegister] at main
  have x10F : fin.getReg .x10 = workSlot (64 + 8 * k + count) := by rw [keep .x10 (by simp), x10B]
  have x21F : fin.getReg .x21 = BitVec.ofNat 64 count := by
    rw [mainF .x21 (by simp [MainRegister]), inv.counter]
  obtain ⟨pC, x10C, x21C, memC, regsC⟩ := cctlEnd_fields fin k count hk hc pcF x10F x21F
  have runC := run_cctl fin pcF
  have x20C : (cctlEnd fin).getReg .x20 = BitVec.ofNat 64 j := by
    rw [regsC .x20 (by decide) (by decide) (by decide), mainF .x20 (by simp [MainRegister]), cj]
  have test : BitVec.ult ((cctlEnd fin).getReg .x21) ((cctlEnd fin).getReg .x20) =
      decide (count + 1 < j) := by
    rw [x21C, x20C]
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have runE : Runs Program.image (cctlEnd fin) ((cctlEnd fin).setPC
      (BitVec.ofNat 64 (4096 + 4 * (if count + 1 < j then 268 else 286)))) 1 1 := by
    by_cases more : count + 1 < j
    · rw [if_pos more]; exact run_cbltu_taken _ .x21 .x20 pC rfl (by rw [test]; simpa using more)
    · rw [if_neg more]; exact run_cbltu_fall _ .x21 .x20 pC rfl (by rw [test]; simpa using more)
  set fin2 := (cctlEnd fin).setPC (BitVec.ofNat 64 (4096 + 4 * (if count + 1 < j then 268 else 286)))
    with hfin2
  have memE : ∀ a, fin2.getMem a = fin.getMem a := fun a => by rw [hfin2, mem_pc, memC]
  have frameAll : ∀ address, (∀ offset < 4096, address ≠ wordAddress (workSlot (64 + 8 * k + count)) offset) →
      fin2.getMem address = cur.getMem address := by
    intro a h
    rw [memE, frame a (by intro i hi; simp at hi; subst hi; exact h), memB]
  have slotFrame : ∀ index, index < 288 → index ≠ 64 + 8 * k + count →
      SlotMemoryEq cur fin2 (workSlot index) := by
    intro index hi ne offset ho
    exact frameAll _ (fun o oo => ws_ne index _ offset o hi hT ho oo ne)
  refine ⟨fin2, _, _, runB.thenDo (run.thenDo (runC.thenDo runE)), by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rw [hfin2, reg_pc, x21C]
  · rw [hfin2, reg_pc, x10C]
  · rw [frameAll _ (fun o oo => by
      have := ws_ne 259 _ 0 o (by decide) hT (by decide) oo (by omega)
      rwa [wordAddress_zero] at this)]
    exact inv.qWord
  · rw [temporarySlot_work]
    have q := inv.quotientStored
    rw [temporarySlot_work] at q
    exact q.frame (slotFrame 272 (by decide) (by omega))
  · intro col hcol
    rw [coefSlot_work]
    have src := inv.sourceStored col hcol
    rw [coefSlot_work] at src
    exact src.frame (slotFrame _ (by omega) (by omega))
  · intro col hcol
    rw [coefSlot_work]
    by_cases same : col = count
    · subst same
      simp only [Nat.lt_succ_self, ite_true]
      rw [← tv, ← sv]
      exact stored.frame (fun o _ => memE _)
    · have old := inv.targetStored col hcol
      rw [coefSlot_work] at old
      have compare : (col < count + 1) = (col < count) := propext (by omega)
      simp only [compare]
      exact old.frame (slotFrame _ (by omega) (by omega))
  · intro reg main ne21
    rw [hfin2, reg_pc, regsC reg (by rintro rfl; simp [MainRegister] at main)
      (by rintro rfl; simp [MainRegister] at main) ne21, mainF reg main]
    exact inv.registers reg main ne21
  · intro index hi n259 n260 outside
    exact (inv.memory index hi n259 n260 outside).trans (slotFrame index hi (by
      have := outside count before; simp [reduceRowWork] at this; omega))

theorem coefRow_upto (start s0 : State) (k j : Nat) (quotient : Int) (source target : Nat → Int)
    (hj8 : j < 8) (hk : k < 8) (different : j ≠ k)
    (rk : start.getReg .x19 = BitVec.ofNat 64 k) (rj : start.getReg .x20 = BitVec.ofNat 64 j)
    (qBound : quotient.natAbs ≤ 2^29)
    (sourceBound : ∀ col, col < j → (source col).natAbs ≤ 2^coordinateSourceBits true col)
    (targetBound : ∀ col, col < j → (target col).natAbs ≤ 2^coordinateUpdateBits true col)
    (inv0 : CoefRowInv start s0 k j 0 quotient source target) :
    ∀ count, count ≤ j → ∃ cur steps cycles, Runs Program.image s0 cur steps cycles ∧
      cycles ≤ coefPrefixCost count ∧ CoefRowInv start cur k j count quotient source target
  | 0, _ => ⟨s0, 0, 0, Runs.zero _ _, le_refl _, inv0⟩
  | count + 1, h => by
    obtain ⟨cur, steps, cycles, run, cost, inv⟩ :=
      coefRow_upto start s0 k j quotient source target hj8 hk different rk rj qBound sourceBound
        targetBound inv0 count (by omega)
    obtain ⟨fin, st, cy, run2, cost2, inv2⟩ :=
      coefRow_step start cur k j count quotient source target inv (by omega) hj8 hk different rk rj
        qBound sourceBound targetBound
    exact ⟨fin, _, _, run.thenDo run2, by rw [coefPrefixCost]; omega, inv2⟩

theorem run_coefRow (state : State) (k j : Nat) (quotient : Int) (source target : Nat → Int)
    (positive : 0 < j) (hj8 : j < 8) (hk : k < 8) (different : j ≠ k)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 242))
    (counter : state.getReg .x21 = 0#64)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (qStored : StoresInt state (temporarySlot 16) quotient)
    (sourceStored : ∀ col, col < j → StoresInt state (reduceRowSlot true j col) (source col))
    (targetStored : ∀ col, col < j → StoresInt state (reduceRowSlot true k col) (target col))
    (qBound : quotient.natAbs ≤ 2^29)
    (sourceBound : ∀ col, col < j → (source col).natAbs ≤ 2^coordinateSourceBits true col)
    (targetBound : ∀ col, col < j → (target col).natAbs ≤ 2^coordinateUpdateBits true col) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ 15 + coefPrefixCost j ∧ CoefRowInv state finish k j j quotient source target := by
  obtain ⟨run0, inv0⟩ := coefRow_start state k j quotient source target positive hk hj8 pc counter rk
    qStored qBound sourceStored targetStored
  obtain ⟨cur, steps, cycles, run, cost, inv⟩ :=
    coefRow_upto state (cproEnd state) k j quotient source target hj8 hk different rk rj qBound
      sourceBound targetBound inv0 j le_rfl
  exact ⟨cur, _, _, run0.thenDo run, by omega, inv⟩

/-- The fused pivot update `ν[k][j] -= q·d_index` after the coefficient-row loop (286 → 288). -/
theorem run_coefPivot (state : State) (k j index : Nat) (quotient divisor target : Int) (bits : Nat)
    (hk : k < 8) (hj : j < 8) (hi : index ≤ 8) (bitsCap : bits ≤ 6000)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 286))
    (r10 : state.getReg .x10 = workSlot (64 + 8 * k + j))
    (r24 : state.getReg .x24 = BitVec.ofNat 64 index)
    (qWord : state.getMem (workSlot 259) = BitVec.ofInt 64 quotient)
    (dStored : StoresInt state (workSlot (192 + index)) divisor)
    (targetStored : StoresInt state (workSlot (64 + 8 * k + j)) target)
    (qBound : quotient.natAbs ≤ 2^29) (dBound : divisor.natAbs ≤ 2^bits)
    (targetBound : target.natAbs ≤ 2^bits) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ 58 + 25 * (bits / 32 + 1) ∧
      StoresInt finish (workSlot (64 + 8 * k + j)) (target - quotient * divisor) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 288) ∧ MainPreserved state finish ∧
      MemFrame state finish [64 + 8 * k + j] := by
  have hT : 64 + 8 * k + j < 288 := by omega
  have hS : 192 + index < 288 := by omega
  have TS : 64 + 8 * k + j ≠ 192 + index := by omega
  have run0 := run_jalZ state 286 (BitVec.ofInt 21 (-356)) pc (by decide) rfl
  set s1 := execInstrBr state (.JAL .x0 (BitVec.ofInt 21 (-356))) with hs1
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 197) := by
    show state.pc + signExtend21 (BitVec.ofInt 21 (-356)) = _
    rw [pc]; decide
  have mem1 : ∀ a, s1.getMem a = state.getMem a := fun a => jalZ_mem _ _ a
  have reg1 : ∀ reg, s1.getReg reg = state.getReg reg := fun reg => jalZ_regs _ _ reg
  obtain ⟨tn, td, tS, tv⟩ := targetStored
  obtain ⟨dn, dd, dS, dv⟩ := dStored
  have tS1 := stores_of_mem mem1 tS
  have dS1 := stores_of_mem mem1 dS
  obtain ⟨pB, x11B, x5B, x9B, x12B, x13B, x1B, memB, regsB⟩ :=
    cpvEnd_fields s1 (64 + 8 * k + j) index quotient tn dn td.length dd.length hi pc1
      (by rw [reg1, r10]) (by rw [reg1, r24]) (by rw [mem1, qWord])
      (by rw [tS1.1, bitWord_eq]) (by rw [dS1.1, bitWord_eq]) tS1.2.1 dS1.2.1
  have runB := run_cpv s1 (64 + 8 * k + j) index hT hi pc1 (by rw [reg1, r10]) (by rw [reg1, r24])
  have x10B : (cpvEnd s1).getReg .x10 = workSlot (64 + 8 * k + j) := by
    rw [regsB .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), reg1, r10]
  have lenT : td.length ≤ bits / 32 + 1 := Axpy.stores_length tS _ (by rw [tv]; exact targetBound)
  have lenS : dd.length ≤ bits / 32 + 1 := Axpy.stores_length dS _ (by rw [dv]; exact dBound)
  obtain ⟨fin, st, cy, run, cost, stored, fpc, keep, frame⟩ :=
    run_axpyFrom (cpvEnd s1) (64 + 8 * k + j) (192 + index) tn dn td dd quotient (bits / 32 + 1)
      hT hS TS pB x10B x11B x9B x5B x12B x13B
      (stores_of_mem memB tS1) (stores_of_mem memB dS1) (qBound.trans (by norm_num)) (by omega)
      (by omega) lenT lenS
  have pcF : fin.pc = BitVec.ofNat 64 (4096 + 4 * 211) := by rw [fpc, x1B]; decide
  have runE := run_jalZ fin 211 (BitVec.ofInt 21 308) pcF (by decide) rfl
  refine ⟨_, _, _, run0.thenDo (runB.thenDo (run.thenDo runE)), by omega, ?_, ?_, ?_, ?_⟩
  · rw [← tv, ← dv]; exact stored.frame (fun o _ => jalZ_mem _ _ _)
  · show fin.pc + signExtend21 (BitVec.ofInt 21 308) = _
    rw [pcF]; decide
  · intro reg main
    rw [jalZ_regs, keep reg (Or.inl main), regsB reg, reg1]
    all_goals (rintro rfl; simp [MainRegister] at main)
  · intro a outside
    rw [jalZ_mem, frame a outside, memB, mem1]

end HermiteSVP.RiscvCandidate.MainExecution
