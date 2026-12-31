import Submission.W6.W6CellSafety

/-!
# Wave-6 CellImage64 Subroutine Wrappers & Startup/Exit Execution (`W6ExecCell`)

Transfers `CellImage64` execution cleanly to `w6Image cfg` under `some (w6ExtRegs cfg p k S a b)`
with 100% preservation of all W6 extra scratch memory (`OutsideRegions (w6TightRegs cfg p k a b)`):
1. Polymorphic transfer helpers (`w6_ports_tight`, `w6_transfer_site`, `w6_transfer_sites`,
   `w6_transfer_loop`, `w6_transfer_assign`, `w6_transfer_test`, `w6_transfer_gate`).
2. `w6_phase_dec_at` (`1012 → 2077 / 2081`) and `w6_swap_at` (`2081 → 2978`, peeling
   `w6_hook_2081_swap` + `2082 → 2978` lifted via `w6_lift_regions_cps`).
3. Complete wrapper specs (`blkWrappers`, `3641..3668`):
   - `w6_call_init_at` (`3641`)
   - `w6_call_reduce_test_at` (`3645`)
   - `w6_call_swap_at` (`3654`)
   - `w6_call_hexlll_at` (`3663`)
4. `w6_startup_to_entry_at` (`0 → LBL_w6_entry`) and `w6_exit_output_at` (`2990 → .success`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecCell

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellInitializerSafety64 CellCallChain64 CellMachineCall64 CellIo64.Loops LLLBounds
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Encode HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety

theorem getReg_setReg_ite (s : State) (r1 r2 : Reg) (v : Word) :
    (s.setReg r1 v).getReg r2 = if r2 = .x0 then 0#64 else if r2 = r1 then v else s.getReg r2 := by
  by_cases h2 : r2 = .x0
  · subst h2; simp
  · by_cases h1 : r2 = r1
    · subst h1; simp [h2, getReg_setReg_self s r2 h2]
    · simp [h2, h1, getReg_setReg_ne s r1 r2 (Ne.symm h1)]

/-! ## Section 1: Polymorphic Transfer Helpers (`CellImage64.image` → `w6Image cfg`) -/

theorem w6_ports_tight {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) :
    CellPorts64.Access (w6Image cfg) (some (w6TightRegs cfg p k a b)) (w6Heap cfg p k a b) := by
  have hp0 := hs.tight_ports hkp hp
  refine ⟨hp0.aligned, fun offset hlt hmod => ?_⟩
  have hw := hp0.words offset hlt hmod
  exact ⟨hw.1, hw.2.1, hw.2.2⟩

def Unhooked (i : Nat) : Prop :=
  i < 3562 ∧ i ≠ 988 ∧ i ≠ 2077 ∧ i ≠ 2081 ∧ i ≠ 2978 ∧ i ≠ 2989

theorem w6_code_eq_of_unhooked (cfg : W6Config) {i : Nat} (hu : Unhooked i) :
    (w6Image cfg).code[i]? = CellImage64.image.code[i]? :=
  (w6Image_patched cfg).agree i hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2

private theorem cell_word_2978 :
    CellImage64.image.code[2978]? = some (w6EncodeInstr (.LD .x21 .x29 (BitVec.ofNat 12 24))) := by rfl
private theorem cell_word_2989 :
    CellImage64.image.code[2989]? = some (w6EncodeInstr (.ADDI .x21 .x0 (BitVec.ofNat 12 0))) := by rfl

private theorem hook2978_not_in_mul :
    (Digit32FullMultiply.image.code.all (fun w => w != w6EncodeInstr (.LD .x21 .x29 (BitVec.ofNat 12 24)))) = true := by decide
private theorem hook2989_not_in_mul :
    (Digit32FullMultiply.image.code.all (fun w => w != w6EncodeInstr (.ADDI .x21 .x0 (BitVec.ofNat 12 0)))) = true := by decide
private theorem hook2978_not_in_add :
    (Digit32SignedAdd.image.code.all (fun w => w != w6EncodeInstr (.LD .x21 .x29 (BitVec.ofNat 12 24)))) = true := by decide
private theorem hook2989_not_in_add :
    (Digit32SignedAdd.image.code.all (fun w => w != w6EncodeInstr (.ADDI .x21 .x0 (BitVec.ofNat 12 0)))) = true := by decide
private theorem hook2978_not_in_flr :
    (Digit32Floor.image.code.all (fun w => w != w6EncodeInstr (.LD .x21 .x29 (BitVec.ofNat 12 24)))) = true := by decide
private theorem hook2989_not_in_flr :
    (Digit32Floor.image.code.all (fun w => w != w6EncodeInstr (.ADDI .x21 .x0 (BitVec.ofNat 12 0)))) = true := by decide

private theorem not_eq_of_all_ne {xs : List (BitVec 32)} {w : BitVec 32} {idx j : Nat}
    (hcode : CellImage64.image.code[idx]? = some w)
    (hall : xs.all (fun x => x != w) = true)
    (hj : j < xs.length) (heq : CellImage64.image.code[idx]? = xs[j]?) : False := by
  have hmem := List.all_eq_true.mp hall xs[j] (List.getElem_mem hj)
  rw [List.getElem?_eq_getElem hj, hcode] at heq
  have hxw : xs[j] = w := Option.some.inj heq.symm
  rw [hxw] at hmem; simp at hmem

private theorem w6_transfer_link (cfg : W6Config) {caller start count entry : Nat} {offset : BitVec 21}
    (hc : Unhooked caller) (hret : Unhooked (start + count))
    (h : Link CellImage64.image caller start count entry offset) :
    Link (w6Image cfg) caller start count entry offset where
  callerBound := h.callerBound
  bounded := h.bounded
  callWord := by rw [w6_code_eq_of_unhooked cfg hc]; exact h.callWord
  returnWord := by rw [w6_code_eq_of_unhooked cfg hret]; exact h.returnWord
  lands := h.lands

theorem w6_transfer_call_code (cfg : W6Config) {call : CellMachineCall64.Call} {caller : Nat}
    (hc : Unhooked caller) (h : call.Code CellImage64.image caller) :
    call.Code (w6Image cfg) caller := by
  cases call with
  | small t v =>
    rcases h with ⟨start, off, hlink, hbody⟩
    have hge := cell_jalr_return_ge_3029 hlink.returnWord
    refine ⟨start, off, w6_transfer_link cfg hc ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ hlink, ?_⟩
    intro j hj
    rw [w6_code_eq_of_unhooked cfg ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]; exact hbody j hj
  | copy t a =>
    rcases h with ⟨start, off, hlink, hbody⟩
    have hge := cell_jalr_return_ge_3029 hlink.returnWord
    refine ⟨start, off, w6_transfer_link cfg hc ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ hlink, ?_⟩
    intro j hj
    rw [w6_code_eq_of_unhooked cfg ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]; exact hbody j hj
  | mul t a b =>
    rcases h with ⟨start, off, hlink, hbody⟩
    have hge := cell_jalr_return_ge_3029 hlink.returnWord
    refine ⟨start, off, w6_transfer_link cfg hc ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ hlink, ?_⟩
    intro j hj
    have hne78 : start + j ≠ 2978 := fun heq =>
      not_eq_of_all_ne (j := j) cell_word_2978 hook2978_not_in_mul (by have : 53 ≤ Digit32FullMultiply.image.code.length := (by decide); omega)
        (by rw [← heq]; exact hbody j hj)
    have hne89 : start + j ≠ 2989 := fun heq =>
      not_eq_of_all_ne (j := j) cell_word_2989 hook2989_not_in_mul (by have : 53 ≤ Digit32FullMultiply.image.code.length := (by decide); omega)
        (by rw [← heq]; exact hbody j hj)
    rw [w6_code_eq_of_unhooked cfg ⟨by omega, by omega, by omega, by omega, hne78, hne89⟩]; exact hbody j hj
  | add t a b =>
    rcases h with ⟨start, off, hlink, hbody⟩
    have hge := cell_jalr_return_ge_3029 hlink.returnWord
    refine ⟨start, off, w6_transfer_link cfg hc ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ hlink, ?_⟩
    intro j hj
    have hne78 : start + j ≠ 2978 := fun heq =>
      not_eq_of_all_ne (j := j) cell_word_2978 hook2978_not_in_add (by have : 121 ≤ Digit32SignedAdd.image.code.length := (by decide); omega)
        (by rw [← heq]; exact hbody j hj)
    have hne89 : start + j ≠ 2989 := fun heq =>
      not_eq_of_all_ne (j := j) cell_word_2989 hook2989_not_in_add (by have : 121 ≤ Digit32SignedAdd.image.code.length := (by decide); omega)
        (by rw [← heq]; exact hbody j hj)
    rw [w6_code_eq_of_unhooked cfg ⟨by omega, by omega, by omega, by omega, hne78, hne89⟩]; exact hbody j hj
  | sub t a b =>
    rcases h with ⟨start, off, hlink, hbody⟩
    have hge := cell_jalr_return_ge_3029 hlink.returnWord
    refine ⟨start, off, w6_transfer_link cfg hc ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ hlink, ?_⟩
    intro j hj
    have hne78 : start + j ≠ 2978 := fun heq =>
      not_eq_of_all_ne (j := j) cell_word_2978 hook2978_not_in_add (by have : 121 ≤ Digit32SignedAdd.image.code.length := (by decide); omega)
        (by rw [← heq]; exact hbody j hj)
    have hne89 : start + j ≠ 2989 := fun heq =>
      not_eq_of_all_ne (j := j) cell_word_2989 hook2989_not_in_add (by have : 121 ≤ Digit32SignedAdd.image.code.length := (by decide); omega)
        (by rw [← heq]; exact hbody j hj)
    rw [w6_code_eq_of_unhooked cfg ⟨by omega, by omega, by omega, by omega, hne78, hne89⟩]; exact hbody j hj
  | floor t a b =>
    rcases h with ⟨start, off, hlink, hbody⟩
    have hge := cell_jalr_return_ge_3029 hlink.returnWord
    refine ⟨start, off, w6_transfer_link cfg hc ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ hlink, ?_⟩
    intro j hj
    have hne78 : start + j ≠ 2978 := fun heq =>
      not_eq_of_all_ne (j := j) cell_word_2978 hook2978_not_in_flr (by have : 251 ≤ Digit32Floor.image.code.length := (by decide); omega)
        (by rw [← heq]; exact hbody j hj)
    have hne89 : start + j ≠ 2989 := fun heq =>
      not_eq_of_all_ne (j := j) cell_word_2989 hook2989_not_in_flr (by have : 251 ≤ Digit32Floor.image.code.length := (by decide); omega)
        (by rw [← heq]; exact hbody j hj)
    rw [w6_code_eq_of_unhooked cfg ⟨by omega, by omega, by omega, by omega, hne78, hne89⟩]; exact hbody j hj
  | abs t =>
    exact ⟨h.1, by rw [w6_code_eq_of_unhooked cfg hc]; exact h.2⟩

theorem w6_transfer_site (cfg : W6Config) {call : CellMachineCall64.Call} {start : Nat}
    (hrange : ∀ i, start ≤ i → i ≤ start + call.steps → Unhooked i)
    (h : call.Site CellImage64.image start) :
    call.Site (w6Image cfg) start where
  bounded := h.bounded
  setupCode := fun i hi => by
    rw [w6_code_eq_of_unhooked cfg (hrange (start + i) (by omega) (by omega))]
    exact h.setupCode i hi
  leafCode := w6_transfer_call_code cfg (hrange (start + call.steps) (by omega) le_rfl) h.leafCode

theorem w6_transfer_sites (cfg : W6Config) {calls : List CellMachineCall64.Call} {start : Nat}
    (hrange : ∀ i, start ≤ i → i < start + span calls → Unhooked i)
    (h : Sites CellImage64.image start calls) :
    Sites (w6Image cfg) start calls := by
  induction calls generalizing start with
  | nil => exact True.intro
  | cons call calls ih =>
    have hspan : span (call :: calls) = (call.steps + 1) + span calls := rfl
    refine ⟨w6_transfer_site cfg (fun i h1 h2 => hrange i h1 (by omega)) h.1,
      ih (fun i h1 h2 => hrange i (by omega) (by omega)) h.2⟩

theorem w6_transfer_loop (cfg : W6Config) {head tailStart index bound : Nat} {exitOff backOff : BitVec 21}
    (hhead : ∀ i, head ≤ i → i < head + 4 → Unhooked i)
    (htail : ∀ i, tailStart ≤ i → i < tailStart + 4 → Unhooked i)
    (h : ControlLoop64.Code CellImage64.image head tailStart index bound exitOff backOff) :
    ControlLoop64.Code (w6Image cfg) head tailStart index bound exitOff backOff where
  ordered := h.ordered
  small := h.small
  indexSmall := h.indexSmall
  boundSmall := h.boundSmall
  loadIndex := by rw [w6_code_eq_of_unhooked cfg (hhead head (by omega) (by omega))]; exact h.loadIndex
  loadBound := by rw [w6_code_eq_of_unhooked cfg (hhead (head + 1) (by omega) (by omega))]; exact h.loadBound
  branch := by rw [w6_code_eq_of_unhooked cfg (hhead (head + 2) (by omega) (by omega))]; exact h.branch
  exit := by rw [w6_code_eq_of_unhooked cfg (hhead (head + 3) (by omega) (by omega))]; exact h.exit
  tailLoad := by rw [w6_code_eq_of_unhooked cfg (htail tailStart (by omega) (by omega))]; exact h.tailLoad
  tailAdd := by rw [w6_code_eq_of_unhooked cfg (htail (tailStart + 1) (by omega) (by omega))]; exact h.tailAdd
  tailStore := by rw [w6_code_eq_of_unhooked cfg (htail (tailStart + 2) (by omega) (by omega))]; exact h.tailStore
  tailJump := by rw [w6_code_eq_of_unhooked cfg (htail (tailStart + 3) (by omega) (by omega))]; exact h.tailJump
  exitTarget := h.exitTarget
  backTarget := h.backTarget

theorem w6_transfer_assign (cfg : W6Config) {slot : Fin 64} {val : CellIndex64.Scalar} {start : Nat}
    (hrange : ∀ i, start ≤ i → i < start + (CellControlAssign64.block slot val).length → Unhooked i)
    (h : ∀ i (hi : i < (CellControlAssign64.block slot val).length),
      (CellImage64.image.code[start + i]?).bind decodeInstruction =
        some (.base (CellControlAssign64.block slot val)[i])) :
    ∀ i (hi : i < (CellControlAssign64.block slot val).length),
      ((w6Image cfg).code[start + i]?).bind decodeInstruction =
        some (.base (CellControlAssign64.block slot val)[i]) := by
  intro i hi
  rw [w6_code_eq_of_unhooked cfg (hrange (start + i) (by omega) (by omega))]
  exact h i hi

theorem w6_transfer_test (cfg : W6Config) {start : Nat} {op : CellMachineCall64.Operand}
    (hrange : ∀ i, start ≤ i → i < start + op.index.block.length + 18 → Unhooked i)
    (h : CellTest64.Code CellImage64.image start op) :
    CellTest64.Code (w6Image cfg) start op where
  small := h.small
  pointer := fun i hi => by
    have hlen : (CellIndex64.pointerBlock op.index op.kind .destination).length = op.index.block.length + 11 := by
      unfold CellIndex64.pointerBlock
      rw [List.length_append]
      have h11 : (CellAddress64.block op.kind .destination).length = 11 := by cases op.kind <;> rfl
      omega
    rw [w6_code_eq_of_unhooked cfg (hrange (start + i) (by omega) (by omega))]
    exact h.pointer i hi
  negative := fun i hi => by
    rw [w6_code_eq_of_unhooked cfg (hrange (start + op.index.block.length + 11 + i) (by omega) (by omega))]
    exact h.negative i hi

theorem w6_transfer_gate (cfg : W6Config) {start target : Nat} {cond : ControlGate64.Condition}
    {l r : Reg} {off : BitVec 21}
    (h0 : Unhooked start) (h1 : Unhooked (start + 1))
    (h : ControlGate64.Code CellImage64.image start target cond l r off) :
    ControlGate64.Code (w6Image cfg) start target cond l r off where
  small := h.small
  branch := by rw [w6_code_eq_of_unhooked cfg h0]; exact h.branch
  jump := by rw [w6_code_eq_of_unhooked cfg h1]; exact h.jump
  target := h.target

private theorem unhooked_phase {i : Nat} (h1 : 1012 ≤ i) (h2 : i < 2077) : Unhooked i :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem unhooked_swap {i : Nat} (h1 : 2082 ≤ i) (h2 : i < 2978) : Unhooked i :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ## Section 2: `w6_phase_dec_at` (`1012 → 2077/2081`) and `w6_swap_at` (`2081 → 2978`) -/

private theorem w6_assign_persistent (slot : Fin 64) (val : CellIndex64.Scalar) (s : State) (heap : Nat)
    (base : s.getReg .x29 = BitVec.ofNat 64 heap) (space : heap + scratchBytes ≤ 2 ^ 64)
    (changed : List Nat) (hmem : slot.val ∈ changed) :
    Persistent s (CellControlAssign64.state slot val s) heap changed where
  controls := fun idx hlt hnm => by
    have hne : idx ≠ slot.val := fun heq => hnm (heq ▸ hmem)
    rw [show (CellControlAssign64.state slot val s).getMem (slotAddress heap idx) =
      (s.setMem (slotAddress heap slot.val) (val.evalWord s)).getMem (slotAddress heap idx) by
      simp [MachineState.getMem, CellControlAssign64.state_memory slot val s heap base]]
    exact getMem_setMem_ne s _ _ _ (CellControl64.slots_apart heap idx slot.val space hlt slot.isLt hne)
  registers := fun r hr =>
    CellControlAssign64.state_register slot val s r (by rcases hr with rfl | rfl <;> decide)

private theorem w6_addr_outside {cfg : W6Config} {p k a b off : Nat} (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hal : off % 8 = 0)
    (hspace : w6Heap cfg p k a b + w6TotalScratchBytes ≤ 2 ^ 64) :
    OutsideRegions (w6TightRegs cfg p k a b) (w6Addr (w6Heap cfg p k a b) off) :=
  w6Addr_outside_tightRegs hoff hal hspace

private theorem w6_sizeIndex_complete_at (cfg : W6Config) (regions : Option MemoryRegions) (heap k u : Nat)
    (values : Heap) (s : State) (pc : s.pc = pcAt 1084) (base : s.getReg .x29 = BitVec.ofNat 64 heap)
    (kValue : s.getMem (slotAddress heap 3) = BitVec.ofNat 64 k)
    (uValue : s.getMem (slotAddress heap 4) = BitVec.ofNat 64 u) (inside : u < k)
    (realizes : Realizes s heap values) (space : heap + scratchBytes ≤ 2 ^ 64)
    (ports : CellPorts64.Access (w6Image cfg) regions heap) :
    CellBody64.Result (w6Image cfg) regions 1091 heap s (CellSizeIndex64.state s) values 7 7 ∧
      (CellSizeIndex64.state s).getMem (slotAddress heap 5) = BitVec.ofNat 64 (k - u - 1) ∧
      (CellSizeIndex64.state s).getMem (slotAddress heap 12) = BitVec.ofNat 64 (k - u) := by
  have firstRun : Cps (w6Image cfg) regions s (CellSizeIndex64.first s) 5 5 := by
    intro fuel
    exact StraightExecution.block_at CellSizeIndex64.firstBlock (SignedControl.advances_of_all _ (by rfl))
      (w6Image cfg) 1084 (by decide)
      (fun i hi => by
        rw [w6_code_eq_of_unhooked cfg (unhooked_phase (by omega) (by
          have : CellSizeIndex64.firstBlock.length = 5 := rfl; omega))]
        exact CellImage64.decoded_slice CellImage64.image 1084 CellSizeIndex64.firstBlock (by rfl) i hi)
      s pc fuel regions (CellSizeIndex64.first_safe (w6Image cfg) regions heap ports s base)
  have nextPC : (CellSizeIndex64.first s).pc = pcAt 1089 := by rw [CellSizeIndex64.first_pc, pc]; rfl
  have lastRun : Cps (w6Image cfg) regions (CellSizeIndex64.first s) (CellSizeIndex64.state s) 2 2 := by
    intro fuel
    exact StraightExecution.block_at CellSizeIndex64.lastBlock (SignedControl.advances_of_all _ (by rfl))
      (w6Image cfg) 1089 (by decide)
      (fun i hi => by
        rw [w6_code_eq_of_unhooked cfg (unhooked_phase (by omega) (by
          have : CellSizeIndex64.lastBlock.length = 2 := rfl; omega))]
        exact CellImage64.decoded_slice CellImage64.image 1089 CellSizeIndex64.lastBlock (by rfl) i hi)
      (CellSizeIndex64.first s) nextPC fuel regions
      (CellSizeIndex64.last_safe (w6Image cfg) regions heap ports (CellSizeIndex64.first s)
        ((CellSizeIndex64.first_register s .x29 (by decide)).trans base))
  have hbase : CellBody64.Result CellImage64.image none 1091 heap s (CellSizeIndex64.state s) values 7 7 ∧
      (CellSizeIndex64.state s).getMem (slotAddress heap 5) = BitVec.ofNat 64 (k - u - 1) ∧
      (CellSizeIndex64.state s).getMem (slotAddress heap 12) = BitVec.ofNat 64 (k - u) :=
    CellSizeIndex64.complete_at none heap k u values s pc base kValue uValue inside realizes space
      (by
        refine ⟨ports.aligned, fun off hlt hmod => ?_⟩
        exact ⟨rfl, rfl, (ports.words off hlt hmod).2.2⟩)
  exact ⟨⟨firstRun.trans lastRun, hbase.1.pc, hbase.1.realizes, hbase.1.controls, hbase.1.registers⟩,
    hbase.2.1, hbase.2.2⟩

private theorem w6_sizeColumn_at (cfg : W6Config) (regions : Option MemoryRegions) (heap n j : Nat)
    (values : Heap) (s : State) (pc : s.pc = pcAt 1091) (base : s.getReg .x29 = BitVec.ofNat 64 heap)
    (small : n ≤ 1024) (index : j < 1024)
    (storedJ : s.getMem (slotAddress heap 5) = BitVec.ofNat 64 j)
    (storedNext : s.getMem (slotAddress heap 12) = BitVec.ofNat 64 (j + 1))
    (storedN : s.getMem (slotAddress heap 2) = BitVec.ofNat 64 n)
    (realizes : Realizes s heap values) (space : heap + scratchBytes ≤ 2 ^ 64)
    (access : CellPorts64.Access (w6Image cfg) regions heap)
    (safe : AllSafe (CellReductionSafety64.selectedCalls values n j) values) :
    ∃ t steps cycles, CellBody64.Result (w6Image cfg) regions 1684 heap s t
        (CellReduction64.reducedColumn values n j) steps cycles ∧
      Persistent s t heap [7] ∧
      steps ≤ CellSizeColumn64Execution.budget stepLimit n j ∧
      cycles ≤ CellSizeColumn64Execution.budget cycleLimit n j := by
  let checked := CellPlan64.executeCalls (CellReduction64.guardPlan j) values
  have hguard_safe : AllSafe (CellReduction64.guardPlan j) values := by
    unfold CellReductionSafety64.selectedCalls at safe
    split at safe
    · exact ((allSafe_append _ _ _).mp safe).1
    · exact safe
  have concreteGuard := CellController64Calls.guard_concrete s heap j base index storedJ storedNext
  have safeGuard : AllSafe (physicalCalls CellController64Calls.guard s) values := by
    rw [concreteGuard]; exact hguard_safe
  obtain ⟨a, sa, ca, guardRes, saBound, caBound⟩ := chain_at CellController64Calls.guard (w6Image cfg) regions
    1091 heap (w6_transfer_sites cfg (fun i h1 h2 => unhooked_phase (by omega) (by
      have : span CellController64Calls.guard = 112 := rfl; omega)) CellController64Calls.guard_sites)
    s pc base values realizes space access safeGuard
  rw [concreteGuard] at guardRes
  have accA : CellBody64.Result (w6Image cfg) regions 1203 heap s a checked sa ca := CellBody64.Result.of_chain guardRes
  have frameA : Persistent s a heap [7] := CellSizeTaken64Execution.chain_persistent guardRes
  have baseA := (accA.registers .x29 (Or.inl rfl)).trans base
  -- Decision `1203 → (if negative checked then 1224 else 1684)`
  have front := CellTest64.run_at (w6_transfer_test cfg (fun i h1 h2 => unhooked_phase (by omega) (by
    have : CellImage64.sizeTest.index.block.length = 1 := rfl; omega)) CellImage64.size_test_code)
    access a accA.pc baseA (by change 2 < 4; decide)
  have readyPC : (CellTest64.state CellImage64.sizeTest a).pc = pcAt 1222 :=
    CellTest64.state_pc CellImage64.sizeTest a 1203 accA.pc
  have gate := ControlGate64.run_at (regions := regions)
    (w6_transfer_gate cfg (unhooked_phase (by omega) (by omega)) (unhooked_phase (by omega) (by omega))
      CellImage64.gate_1222) _ readyPC
  have afterPC := ControlGate64.state_pc CellImage64.gate_1222 _ readyPC
  have test := CellSizeColumn64Execution.decision_test a heap checked baseA accA.realizes
  have decExec := front.trans gate
  unfold ControlGate64.cost at decExec
  rw [test] at decExec afterPC
  have decMem : (CellSizeColumn64Execution.decisionState a).mem = a.mem :=
    (ControlGate64.state_memory .different .x2 .x0 (BitVec.ofNat 21 1844) _).trans
      (CellTest64.state_memory CellImage64.sizeTest a)
  have decReg : ∀ r, r = .x29 ∨ r = .x30 → (CellSizeColumn64Execution.decisionState a).getReg r = a.getReg r := by
    intro r kept
    exact (ControlGate64.state_register .different .x2 .x0 (BitVec.ofNat 21 1844) _ r).trans
      (CellTest64.state_register CellImage64.sizeTest a r (by rcases kept with rfl | rfl <;> decide))
  have decRes : CellBody64.Result (w6Image cfg) regions
      (if CellSizeColumn64Execution.negative checked then 1224 else 1684) heap a
      (CellSizeColumn64Execution.decisionState a) checked
      (CellSizeColumn64Execution.decisionSteps checked) (CellSizeColumn64Execution.decisionCycles checked) := by
    apply CellBody64.of_memory (realizes := accA.realizes) (memory := decMem) (registers := decReg)
    · by_cases take : CellSizeColumn64Execution.negative checked <;>
        simpa only [CellSizeColumn64Execution.decisionState, CellSizeColumn64Execution.decisionSteps,
          CellSizeColumn64Execution.decisionCycles, CellImage64.sizeTest, CellIndex64.Index.block,
          CellIndex64.Scalar.block, List.length_singleton, take, decide_true, decide_false,
          Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd] using decExec
    · by_cases take : CellSizeColumn64Execution.negative checked <;>
        simpa only [CellSizeColumn64Execution.decisionState, take, decide_true, decide_false,
          Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd] using afterPC
  have accB := accA.trans decRes
  have frameB := frameA.trans (Persistent.of_memory decMem decReg heap [7])
  by_cases take : CellSizeColumn64Execution.negative checked
  · -- Taken branch: `1224 → 1684`
    have hneg_lt : checked (CellReduction64.wide 2) < 0 := take
    have takenSafe : AllSafe (CellReduction64.takenPlan n j) checked := by
      unfold CellReductionSafety64.selectedCalls at safe
      rw [if_pos hneg_lt, allSafe_append] at safe
      exact safe.2
    let b0 := CellSizeColumn64Execution.decisionState a
    have pcB : b0.pc = pcAt 1224 := by simpa only [if_pos take] using accB.pc
    have baseB := (accB.registers .x29 (Or.inl rfl)).trans base
    have storedJB : b0.getMem (slotAddress heap 5) = BitVec.ofNat 64 j :=
      (frameB.controls 5 (by decide) (by decide)).trans storedJ
    have storedNextB : b0.getMem (slotAddress heap 12) = BitVec.ofNat 64 (j + 1) :=
      (frameB.controls 12 (by decide) (by decide)).trans storedNext
    have storedNB : b0.getMem (slotAddress heap 2) = BitVec.ofNat 64 n :=
      (frameB.controls 2 (by decide) (by decide)).trans storedN
    let prepared := CellPlan64.executeCalls (CellReduction64.quotientPlan j) checked
    let basisChanged := CellPlan64.executeCalls (CellReduction64.basisPlan n j) prepared
    let prefixChanged := CellPlan64.executeCalls (CellReduction64.nuPlan j) basisChanged
    have parts : AllSafe (CellReduction64.quotientPlan j) checked ∧
        AllSafe (CellReduction64.basisPlan n j) prepared ∧
        AllSafe (CellReduction64.nuPlan j) basisChanged ∧ AllSafe (CellReduction64.pivotStep j) prefixChanged := by
      simpa only [CellReduction64.takenPlan, CellReduction64.updatePlan, allSafe_append,
        CellPlan64.executeCalls_append, and_assoc, prepared, basisChanged, prefixChanged] using takenSafe
    -- 1. Quotient chain `1224 → 1361`
    have cQ := CellController64Calls.quotient_concrete b0 heap j baseB index storedNextB
    obtain ⟨q1, sq1, cq1, rQ, sq1B, cq1B⟩ := chain_at CellController64Calls.quotient (w6Image cfg) regions
      1224 heap (w6_transfer_sites cfg (fun i h1 h2 => unhooked_phase (by omega) (by
        have : span CellController64Calls.quotient = 137 := rfl; omega)) CellController64Calls.quotient_sites)
      b0 pcB baseB checked accB.realizes space access (by rw [cQ]; exact parts.1)
    rw [cQ] at rQ
    have accQ : CellBody64.Result (w6Image cfg) regions 1361 heap b0 q1 prepared sq1 cq1 :=
      CellBody64.Result.of_chain rQ
    have frQ := CellSizeTaken64Execution.chain_persistent rQ
    have baseQ := (accQ.registers .x29 (Or.inl rfl)).trans baseB
    -- 2. Assign slot 7 := 0 (`1361 → 1363`) + basisStep loop (`1363 → 1473`)
    have asgn1 := CellControlAssign64.complete_at ⟨7, by decide⟩ (.literal 0) (w6Image cfg) regions
      1361 heap (by decide)
      (w6_transfer_assign cfg (fun i h1 h2 => unhooked_phase (by omega) (by
        have : (CellControlAssign64.block ⟨7, by decide⟩ (.literal 0)).length = 2 := rfl; omega))
        CellImage64.assign_size_basis_coordinates) q1 accQ.pc baseQ prepared accQ.realizes space access
    let q2 := CellControlAssign64.state ⟨7, by decide⟩ (.literal 0) q1
    have accQ2 := accQ.trans (CellBody64.Result.of_assign asgn1 (by decide))
    have frQ2 := frQ.trans (w6_assign_persistent ⟨7, by decide⟩ (.literal 0) q1 heap baseQ space [7] (by simp))
    have baseQ2 := (accQ2.registers .x29 (Or.inl rfl)).trans baseB
    have inpB : Input q2 heap 7 2 0 n :=
      ⟨baseQ2, asgn1.assigned, (accQ2.controls 2 (by decide)).trans storedNB⟩
    have hstJ2 : q2.getMem (slotAddress heap 5) = BitVec.ofNat 64 j :=
      (frQ2.controls 5 (by decide) (by decide)).trans storedJB
    have hbasis_init : Realizes q2 heap (CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.basisStepPlan j l) prepared 0) :=
      accQ2.realizes
    obtain ⟨q3, sq3, cq3, runQ3, pcQ3, _, realQ3, frQ3, sq3B, cq3B⟩ :=
      CellPlanLoop64.run_at
        (w6_transfer_loop cfg (fun i h1 h2 => unhooked_phase (by omega) (by omega))
          (fun i h1 h2 => unhooked_phase (by omega) (by omega)) CellImage64.loop_size_basis_coordinates)
        (ports _ _ heap 7 2 access space (by decide) (by decide) (by decide)) space
        (fun l => CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.basisStepPlan j l) prepared l)
        q2 0 n (by omega) inpB hbasis_init (by omega) accQ2.pc (fun l u active inv lInp ePC => by
          have v5 : u.getMem (slotAddress heap 5) = BitVec.ofNat 64 j :=
            (inv.persistent.controls 5 (by decide) (by simp)).trans hstJ2
          have cBS := CellController64Calls.basisStep_concrete u heap j l lInp.base index (by omega) v5 lInp.indexValue
          have hsf := CellSafeSequence64.range_step (CellReduction64.basisStep j) prepared n l parts.2.1 active
          obtain ⟨v, sv, cv, rv, svB, cvB⟩ := chain_at CellController64Calls.basisStep (w6Image cfg) regions
            1367 heap (w6_transfer_sites cfg (fun i h1 h2 => unhooked_phase (by omega) (by
              have : span CellController64Calls.basisStep = 102 := rfl; omega)) CellController64Calls.basisStep_sites)
            u ePC lInp.base _ inv.realizes space access (by rw [cBS]; exact hsf)
          have hnx : CellPlan64.executeCalls (physicalCalls CellController64Calls.basisStep u)
              (CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.basisStepPlan j l) prepared l) =
              CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.basisStepPlan j l) prepared (l + 1) := by
            rw [cBS]; exact (CellCoordinate64Execution.firstCalls_succ (fun l => CellController64Calls.basisStepPlan j l) prepared l).symm
          rw [hnx] at rv
          exact ⟨v, sv, cv, rv, svB, cvB⟩)
    have hbasis_eq : CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.basisStepPlan j l) prepared n = basisChanged := by
      simp [basisChanged, CellReduction64.basisPlan, CellCoordinate64Execution.firstCalls]
      rfl
    rw [hbasis_eq] at realQ3
    have accQ3 := accQ2.trans (CellBody64.Result.of_persistent runQ3 pcQ3 realQ3 frQ3 (by decide))
    have frQ3' := frQ2.trans frQ3
    have baseQ3 := (accQ3.registers .x29 (Or.inl rfl)).trans baseB
    -- 3. Assign slot 7 := 0 (`1473 → 1475`) + nuStep loop (`1475 → 1585`)
    have asgn2 := CellControlAssign64.complete_at ⟨7, by decide⟩ (.literal 0) (w6Image cfg) regions
      1473 heap (by decide)
      (w6_transfer_assign cfg (fun i h1 h2 => unhooked_phase (by omega) (by
        have : (CellControlAssign64.block ⟨7, by decide⟩ (.literal 0)).length = 2 := rfl; omega))
        CellImage64.assign_size_nu_prefix) q3 accQ3.pc baseQ3 basisChanged accQ3.realizes space access
    let q4 := CellControlAssign64.state ⟨7, by decide⟩ (.literal 0) q3
    have accQ4 := accQ3.trans (CellBody64.Result.of_assign asgn2 (by decide))
    have frQ4 := frQ3'.trans (w6_assign_persistent ⟨7, by decide⟩ (.literal 0) q3 heap baseQ3 space [7] (by simp))
    have baseQ4 := (accQ4.registers .x29 (Or.inl rfl)).trans baseB
    have hstJ4 : q4.getMem (slotAddress heap 5) = BitVec.ofNat 64 j :=
      (frQ4.controls 5 (by decide) (by decide)).trans storedJB
    have inpN : Input q4 heap 7 5 0 j := ⟨baseQ4, asgn2.assigned, hstJ4⟩
    have hnu_init : Realizes q4 heap (CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.nuStepPlan j l) basisChanged 0) :=
      accQ4.realizes
    obtain ⟨q5, sq5, cq5, runQ5, pcQ5, _, realQ5, frQ5, sq5B, cq5B⟩ :=
      CellPlanLoop64.run_at
        (w6_transfer_loop cfg (fun i h1 h2 => unhooked_phase (by omega) (by omega))
          (fun i h1 h2 => unhooked_phase (by omega) (by omega)) CellImage64.loop_size_nu_prefix)
        (ports _ _ heap 7 5 access space (by decide) (by decide) (by decide)) space
        (fun l => CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.nuStepPlan j l) basisChanged l)
        q4 0 j (by omega) inpN hnu_init (by omega) accQ4.pc (fun l u active inv lInp ePC => by
          have v5 : u.getMem (slotAddress heap 5) = BitVec.ofNat 64 j :=
            (inv.persistent.controls 5 (by decide) (by simp)).trans hstJ4
          have cNS := CellController64Calls.nuStep_concrete u heap j l lInp.base index (by omega) v5 lInp.indexValue
          have hsf := CellSafeSequence64.range_step (CellReduction64.nuStep j) basisChanged j l parts.2.2.1 active
          obtain ⟨v, sv, cv, rv, svB, cvB⟩ := chain_at CellController64Calls.nuStep (w6Image cfg) regions
            1479 heap (w6_transfer_sites cfg (fun i h1 h2 => unhooked_phase (by omega) (by
              have : span CellController64Calls.nuStep = 102 := rfl; omega)) CellController64Calls.nuStep_sites)
            u ePC lInp.base _ inv.realizes space access (by rw [cNS]; exact hsf)
          have hnx : CellPlan64.executeCalls (physicalCalls CellController64Calls.nuStep u)
              (CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.nuStepPlan j l) basisChanged l) =
              CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.nuStepPlan j l) basisChanged (l + 1) := by
            rw [cNS]; exact (CellCoordinate64Execution.firstCalls_succ (fun l => CellController64Calls.nuStepPlan j l) basisChanged l).symm
          rw [hnx] at rv
          exact ⟨v, sv, cv, rv, svB, cvB⟩)
    have hnu_eq : CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.nuStepPlan j l) basisChanged j = prefixChanged := by
      simp [prefixChanged, CellReduction64.nuPlan, CellCoordinate64Execution.firstCalls]
      rfl
    rw [hnu_eq] at realQ5
    have accQ5 := accQ4.trans (CellBody64.Result.of_persistent runQ5 pcQ5 realQ5 frQ5 (by decide))
    have frQ5' := frQ4.trans frQ5
    have baseQ5 := (accQ5.registers .x29 (Or.inl rfl)).trans baseB
    -- 4. Pivot chain `1585 → 1684`
    have cP := CellController64Calls.pivot_concrete q5 heap j baseQ5 index
      ((frQ5'.controls 5 (by decide) (by decide)).trans storedJB)
      ((frQ5'.controls 12 (by decide) (by decide)).trans storedNextB)
    obtain ⟨q6, sq6, cq6, rP, sq6B, cq6B⟩ := chain_at CellController64Calls.pivot (w6Image cfg) regions
      1585 heap (w6_transfer_sites cfg (fun i h1 h2 => unhooked_phase (by omega) (by
        have : span CellController64Calls.pivot = 99 := rfl; omega)) CellController64Calls.pivot_sites)
      q5 accQ5.pc baseQ5 prefixChanged accQ5.realizes space access (by rw [cP]; exact parts.2.2.2)
    rw [cP] at rP
    have accTaken := accQ5.trans (CellBody64.Result.of_chain rP)
    have frTaken := frQ5'.trans (CellSizeTaken64Execution.chain_persistent rP)
    have hfin_heap : CellPlan64.executeCalls (CellController64Calls.pivotPlan j) prefixChanged =
        CellReduction64.reducedColumn values n j := by
      unfold CellReduction64.reducedColumn
      rw [if_pos hneg_lt]
      simp only [CellReduction64.takenPlan, CellReduction64.updatePlan, CellPlan64.executeCalls_append,
        prefixChanged, basisChanged, prepared, checked]
      rfl
    rw [hfin_heap] at accTaken
    have accTot := (by simpa only [if_pos take] using accB : CellBody64.Result (w6Image cfg) regions 1224 heap s b0 checked _ _).trans accTaken
    refine ⟨q6, _, _, accTot, frameB.trans frTaken, ?_, ?_⟩
    · have hlit : ((CellIndex64.Scalar.literal 0).block Reg.x21).length = 1 := rfl
      unfold CellSizeColumn64Execution.budget CellSizeTaken64Execution.budget CellSizeColumn64Execution.decisionSteps CellControlAssign64.count
      simp only [if_pos take]; omega
    · have hlit : ((CellIndex64.Scalar.literal 0).block Reg.x21).length = 1 := rfl
      unfold CellSizeColumn64Execution.budget CellSizeTaken64Execution.budget CellSizeColumn64Execution.decisionCycles CellControlAssign64.count
      simp only [if_pos take]; omega
  · -- Untaken branch: already at `1684`!
    have hnot_lt : ¬ (checked (CellReduction64.wide 2) < 0) := take
    have hfin_heap : checked = CellReduction64.reducedColumn values n j := by
      unfold CellReduction64.reducedColumn; rw [if_neg hnot_lt]
    have h0 : CellBody64.Result (w6Image cfg) regions 1684 heap s
        (CellSizeColumn64Execution.decisionState a) checked
        (sa + CellSizeColumn64Execution.decisionSteps checked)
        (ca + CellSizeColumn64Execution.decisionCycles checked) := by
      simpa only [if_neg take] using accB
    have accFin : CellBody64.Result (w6Image cfg) regions 1684 heap s
        (CellSizeColumn64Execution.decisionState a) (CellReduction64.reducedColumn values n j)
        (sa + CellSizeColumn64Execution.decisionSteps checked)
        (ca + CellSizeColumn64Execution.decisionCycles checked) :=
      ⟨h0.execution, h0.pc, by rw [← hfin_heap]; exact h0.realizes, h0.controls, h0.registers⟩
    refine ⟨CellSizeColumn64Execution.decisionState a, _, _, accFin, frameB, ?_, ?_⟩
    · unfold CellSizeColumn64Execution.budget CellSizeColumn64Execution.decisionSteps
      simp only [if_neg take]; omega
    · unfold CellSizeColumn64Execution.budget CellSizeColumn64Execution.decisionCycles
      simp only [if_neg take]; omega

/-- Execute full `CellPhase64` + `CellOuter64.decision` (`1012 → 2077/2081`) on `w6Image cfg`
under `some (w6ExtRegs cfg p k S a b)` with 100% preservation of all W6 extra scratch memory! -/
theorem w6_phase_dec_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (n row : Nat) (values : Heap) (s : State)
    (pc : s.pc = pcAt 1012) (base : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (small : n ≤ 1024) (inside : row < n)
    (storedRow : s.getMem (slotAddress (w6Heap cfg p k a b) 3) = BitVec.ofNat 64 row)
    (storedNext : s.getMem (slotAddress (w6Heap cfg p k a b) 10) = BitVec.ofNat 64 (row + 1))
    (storedPrev : s.getMem (slotAddress (w6Heap cfg p k a b) 11) = BitVec.ofNat 64 (row - 1))
    (storedN : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (realizes : Realizes s (w6Heap cfg p k a b) values)
    (safe : AllSafe (CellPhaseSafety64.phaseCalls values n row) values)
    (lovaszSafe : AllSafe (CellLovasz64.plan row) (CellReductionRow64.phase values n row)) :
    ∃ t steps cycles,
      let measured := CellLovasz64.state (CellReductionRow64.phase values n row) row
      CellBody64.Result (w6Image cfg) (some (w6ExtRegs cfg p k S a b))
        (if CellOuter64.negative measured then 2081 else 2077) (w6Heap cfg p k a b) s t measured steps cycles ∧
      steps ≤ CapacityBudget.phaseCap + 22 ∧
      cycles ≤ CapacityBudget.phaseCap + 22 ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) := by
  let heap := w6Heap cfg p k a b
  let tregs := some (w6TightRegs cfg p k a b)
  have hf := hs.layout_facts hkp hp
  have space : heap + scratchBytes ≤ 2 ^ 64 := hf.2.2.2.2
  have access : CellPorts64.Access (w6Image cfg) tregs heap := w6_ports_tight hs hkp hp
  let staged := CellStaging64.stage values row n
  let reduced := CellReductionRow64.columns staged n row
  let committed := CellStaging64.commit reduced row n
  let measured := CellLovasz64.state committed row
  have parts : AllSafe (CellStaging64.stageCalls row n) values ∧
      AllSafe (CellPhaseSafety64.columnsCalls staged n row) staged ∧
      AllSafe (CellStaging64.commitCalls row n) reduced := by
    simpa only [CellPhaseSafety64.phaseCalls, allSafe_append, and_assoc, CellPlan64.executeCalls_append,
      CellPhaseSafety64.columnsCalls_state, CellStaging64.stage, staged, reduced] using safe
  -- 1. Assign slot 7 := 0 (`1012 → 1014`) + Stage loop (`1014 → 1078`)
  have asgnA := CellControlAssign64.complete_at ⟨7, by decide⟩ (.literal 0) (w6Image cfg) tregs
    1012 heap (by decide)
    (w6_transfer_assign cfg (fun i h1 h2 => unhooked_phase (by omega) (by
      have : (CellControlAssign64.block ⟨7, by decide⟩ (.literal 0)).length = 2 := rfl; omega))
      CellImage64.assign_stage_active_row) s pc base values realizes space access
  let sa1 := CellControlAssign64.state ⟨7, by decide⟩ (.literal 0) s
  have accA := CellBody64.Result.of_assign asgnA (by decide)
  have baseA := (accA.registers .x29 (Or.inl rfl)).trans base
  have inpA : Input sa1 heap 7 2 0 n := ⟨baseA, asgnA.assigned, (accA.controls 2 (by decide)).trans storedN⟩
  have stRowA : sa1.getMem (slotAddress heap 3) = BitVec.ofNat 64 row := (accA.controls 3 (by decide)).trans storedRow
  have hst_init : Realizes sa1 heap (CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.stagePlan row l) values 0) := by
    simpa [sa1, CellCoordinate64Execution.firstCalls, CellPlan64.executeCalls] using accA.realizes
  obtain ⟨sb, sbS, sbC, runB, pcB, _, realB, persB, sbB, cbB⟩ :=
    CellPlanLoop64.run_at
      (w6_transfer_loop cfg (fun i h1 h2 => unhooked_phase (by omega) (by omega))
        (fun i h1 h2 => unhooked_phase (by omega) (by omega)) CellImage64.loop_stage_active_row)
      (ports _ _ heap 7 2 access space (by decide) (by decide) (by decide)) space
      (fun l => CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.stagePlan row l) values l)
      sa1 0 n (by omega) inpA hst_init (by omega) accA.pc (fun l u active inv lInp ePC => by
        have v3 : u.getMem (slotAddress heap 3) = BitVec.ofNat 64 row :=
          (inv.persistent.controls 3 (by decide) (by simp)).trans stRowA
        have cSt := CellController64Calls.stage_concrete u heap row l lInp.base (by omega) (by omega) v3 lInp.indexValue
        have hsf := CellSafeSequence64.range_step (CellStaging64.stageStep row) values n l parts.1 active
        obtain ⟨v, sv, cv, rv, svB, cvB⟩ := chain_at CellController64Calls.stage (w6Image cfg) tregs
          1018 heap (w6_transfer_sites cfg (fun i h1 h2 => unhooked_phase (by omega) (by
            have : span CellController64Calls.stage = 56 := rfl; omega)) CellController64Calls.stage_sites)
          u ePC lInp.base _ inv.realizes space access (by rw [cSt]; exact hsf)
        have hnx : CellPlan64.executeCalls (physicalCalls CellController64Calls.stage u)
            (CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.stagePlan row l) values l) =
            CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.stagePlan row l) values (l + 1) := by
          rw [cSt]; exact (CellCoordinate64Execution.firstCalls_succ (fun l => CellController64Calls.stagePlan row l) values l).symm
        rw [hnx] at rv
        exact ⟨v, sv, cv, rv, svB, cvB⟩)
  have hst_eq : CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.stagePlan row l) values n = staged := by
    simp [staged, CellStaging64.stage, CellStaging64.stageCalls, CellCoordinate64Execution.firstCalls]; rfl
  rw [hst_eq] at realB
  have accB := accA.trans (CellBody64.Result.of_persistent runB pcB realB persB (by decide))
  have baseB := (accB.registers .x29 (Or.inl rfl)).trans base
  -- 2. Assign slot 4 := 0 (`1078 → 1080`) + SizeColumns loop (`1080 → 1688`)
  have asgnB := CellControlAssign64.complete_at ⟨4, by decide⟩ (.literal 0) (w6Image cfg) tregs
    1078 heap (by decide)
    (w6_transfer_assign cfg (fun i h1 h2 => unhooked_phase (by omega) (by
      have : (CellControlAssign64.block ⟨4, by decide⟩ (.literal 0)).length = 2 := rfl; omega))
      CellImage64.assign_size_columns) sb accB.pc baseB staged accB.realizes space access
  let sc := CellControlAssign64.state ⟨4, by decide⟩ (.literal 0) sb
  have accC := accB.trans (CellBody64.Result.of_assign asgnB (by decide))
  have baseC := (accC.registers .x29 (Or.inl rfl)).trans base
  have inpC : Input sc heap 4 3 0 row := ⟨baseC, asgnB.assigned, (accC.controls 3 (by decide)).trans storedRow⟩
  have stNC : sc.getMem (slotAddress heap 2) = BitVec.ofNat 64 n := (accC.controls 2 (by decide)).trans storedN
  have colContract : WeightedBody (w6Image cfg) tregs heap 1080 1684 4 3 row
      (fun u => 7 + CellSizeColumn64Execution.budget stepLimit n (row - u - 1))
      (fun u => 7 + CellSizeColumn64Execution.budget cycleLimit n (row - u - 1))
      (BitVec.ofNat 21 2420) (BitVec.ofNat 21 2094724)
      (fun u t => CellSizeColumns64.Invariant sc t heap n row staged u) := by
    constructor
    · intro u t inv
      exact inv.memory (header_memory 4 3 t) (fun r kept => header_register 4 3 t r (by rcases kept with rfl | rfl <;> decide))
    · intro u t inv
      exact inv.memory (terminal_memory 4 3 _ t) (fun r kept => terminal_register 4 3 _ t r (by rcases kept with rfl | rfl <;> decide))
    · intro u t active inv lInp ePC
      obtain ⟨idxRes, jVal, nextVal⟩ := w6_sizeIndex_complete_at cfg tregs heap row u _ t ePC lInp.base
        lInp.boundValue lInp.indexValue active inv.realizes space access
      let indexed := CellSizeIndex64.state t
      have idxFr := CellSizeIndex64.persistent heap t lInp.base space
      have idxBase := (idxRes.registers .x29 (Or.inl rfl)).trans lInp.base
      have dimV : indexed.getMem (slotAddress heap 2) = BitVec.ofNat 64 n :=
        (idxRes.controls 2 (by decide)).trans ((inv.persistent.controls 2 (by decide) (by decide)).trans stNC)
      have succV : indexed.getMem (slotAddress heap 12) = BitVec.ofNat 64 ((row - u - 1) + 1) := by
        rw [show (row - u - 1) + 1 = row - u by omega]; exact nextVal
      obtain ⟨v, sv, cv, colRes, colFr, svB, cvB⟩ := w6_sizeColumn_at cfg tregs heap n (row - u - 1) _ indexed
        idxRes.pc idxBase small (by omega) jVal succV dimV idxRes.realizes space access
        (CellDescending64.current_safe staged n row u active parts.2.1)
      have outBase := (colRes.registers .x29 (Or.inl rfl)).trans idxBase
      have outInp : Input v heap 4 3 u row :=
        ⟨outBase, (colFr.controls 4 (by decide) (by decide)).trans ((idxFr.controls 4 (by decide) (by decide)).trans lInp.indexValue),
          (colFr.controls 3 (by decide) (by decide)).trans ((idxFr.controls 3 (by decide) (by decide)).trans lInp.boundValue)⟩
      have tog := (inv.persistent.trans (idxFr.weaken (by decide))).trans (colFr.weaken (by decide))
      have finP := tog.trans (tail_persistent 4 (BitVec.ofNat 21 2094724) v heap outBase space (by decide) CellSizeColumns64.changed (by decide))
      have finR := stored_realizes (tail_store 4 (BitVec.ofNat 21 2094724) v heap outBase (by decide)) space (by decide) colRes.realizes
      exact ⟨v, 7 + sv, 7 + cv, idxRes.execution.trans colRes.execution, colRes.pc, outInp, ⟨finP, finR⟩, by omega, by omega⟩
  obtain ⟨sd, sdS, sdC, runD, pcD, _, invD, sdB, cdB⟩ := weighted_at
    (w6_transfer_loop cfg (fun i h1 h2 => unhooked_phase (by omega) (by omega))
      (fun i h1 h2 => unhooked_phase (by omega) (by omega)) CellImage64.loop_size_columns)
    (ports _ _ heap 4 3 access space (by decide) (by decide) (by decide))
    colContract (by omega) row 0 (by omega) sc inpC ⟨Persistent.refl sc heap CellSizeColumns64.changed, accC.realizes⟩ accC.pc
  have realD : Realizes sd heap reduced := by
    change Realizes sd heap (CellReductionRow64.columns staged n row)
    rw [← CellDescending64.complete staged n row]; exact invD.realizes
  have accD := accC.trans (CellBody64.Result.of_persistent runD pcD realD invD.persistent (by decide))
  have baseD := (accD.registers .x29 (Or.inl rfl)).trans base
  -- 3. Assign slot 7 := 0 (`1688 → 1690`) + Commit loop (`1690 → 1754`)
  have asgnD := CellControlAssign64.complete_at ⟨7, by decide⟩ (.literal 0) (w6Image cfg) tregs
    1688 heap (by decide)
    (w6_transfer_assign cfg (fun i h1 h2 => unhooked_phase (by omega) (by
      have : (CellControlAssign64.block ⟨7, by decide⟩ (.literal 0)).length = 2 := rfl; omega))
      CellImage64.assign_commit_active_row) sd accD.pc baseD reduced accD.realizes space access
  let se := CellControlAssign64.state ⟨7, by decide⟩ (.literal 0) sd
  have accE := accD.trans (CellBody64.Result.of_assign asgnD (by decide))
  have baseE := (accE.registers .x29 (Or.inl rfl)).trans base
  have inpE : Input se heap 7 2 0 n := ⟨baseE, asgnD.assigned, (accE.controls 2 (by decide)).trans storedN⟩
  have stRowE : se.getMem (slotAddress heap 3) = BitVec.ofNat 64 row := (accE.controls 3 (by decide)).trans storedRow
  have hcm_init : Realizes se heap (CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.commitPlan row l) reduced 0) := by
    simpa [se, CellCoordinate64Execution.firstCalls, CellPlan64.executeCalls] using accE.realizes
  obtain ⟨sf, sfS, sfC, runF, pcF, _, realF, persF, sfB, cfB⟩ :=
    CellPlanLoop64.run_at
      (w6_transfer_loop cfg (fun i h1 h2 => unhooked_phase (by omega) (by omega))
        (fun i h1 h2 => unhooked_phase (by omega) (by omega)) CellImage64.loop_commit_active_row)
      (ports _ _ heap 7 2 access space (by decide) (by decide) (by decide)) space
      (fun l => CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.commitPlan row l) reduced l)
      se 0 n (by omega) inpE hcm_init (by omega) accE.pc (fun l u active inv lInp ePC => by
        have v3 : u.getMem (slotAddress heap 3) = BitVec.ofNat 64 row :=
          (inv.persistent.controls 3 (by decide) (by simp)).trans stRowE
        have cCm := CellController64Calls.commit_concrete u heap row l lInp.base (by omega) (by omega) v3 lInp.indexValue
        have hsf := CellSafeSequence64.range_step (CellStaging64.commitStep row) reduced n l parts.2.2 active
        obtain ⟨v, sv, cv, rv, svB, cvB⟩ := chain_at CellController64Calls.commit (w6Image cfg) tregs
          1694 heap (w6_transfer_sites cfg (fun i h1 h2 => unhooked_phase (by omega) (by
            have : span CellController64Calls.commit = 56 := rfl; omega)) CellController64Calls.commit_sites)
          u ePC lInp.base _ inv.realizes space access (by rw [cCm]; exact hsf)
        have hnx : CellPlan64.executeCalls (physicalCalls CellController64Calls.commit u)
            (CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.commitPlan row l) reduced l) =
            CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.commitPlan row l) reduced (l + 1) := by
          rw [cCm]; exact (CellCoordinate64Execution.firstCalls_succ (fun l => CellController64Calls.commitPlan row l) reduced l).symm
        rw [hnx] at rv
        exact ⟨v, sv, cv, rv, svB, cvB⟩)
  have hcm_eq : CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.commitPlan row l) reduced n = committed := by
    simp [committed, CellStaging64.commit, CellStaging64.commitCalls, CellCoordinate64Execution.firstCalls]; rfl
  rw [hcm_eq] at realF
  have accF := accE.trans (CellBody64.Result.of_persistent runF pcF realF persF (by decide))
  have baseF := (accF.registers .x29 (Or.inl rfl)).trans base
  -- 4. Lovász chain `1754 → 2056`
  have cLov := CellController64Calls.lovasz_concrete sf heap row baseF (by omega)
    ((accF.controls 3 (by decide)).trans storedRow)
    ((accF.controls 10 (by decide)).trans storedNext)
    ((accF.controls 11 (by decide)).trans storedPrev)
  obtain ⟨sg, sgS, sgC, rLov, sgB, cgB⟩ := chain_at CellController64Calls.lovasz (w6Image cfg) tregs
    1754 heap (w6_transfer_sites cfg (fun i h1 h2 => unhooked_phase (by omega) (by
      have : span CellController64Calls.lovasz = 302 := rfl; omega)) CellController64Calls.lovasz_sites)
    sf accF.pc baseF committed accF.realizes space access (by rw [cLov]; exact lovaszSafe)
  rw [cLov] at rLov
  have accG := accF.trans (CellBody64.Result.of_chain rLov)
  have baseG := (accG.registers .x29 (Or.inl rfl)).trans base
  -- 5. Lovász decision `2056 → 2077 / 2081`
  have front := CellTest64.run_at (w6_transfer_test cfg (fun i h1 h2 => unhooked_phase (by omega) (by
    have : CellImage64.lovaszTest.index.block.length = 1 := rfl; omega)) CellImage64.lovasz_test_code)
    access sg accG.pc baseG (by change 3 < 4; decide)
  have readyPC : (CellTest64.state CellImage64.lovaszTest sg).pc = pcAt 2075 :=
    CellTest64.state_pc CellImage64.lovaszTest sg 2056 accG.pc
  have gate := ControlGate64.run_at (regions := tregs)
    (w6_transfer_gate cfg (unhooked_phase (by omega) (by omega)) (unhooked_phase (by omega) (by omega))
      CellImage64.gate_2075) _ readyPC
  have afterPC := ControlGate64.state_pc CellImage64.gate_2075 _ readyPC
  have test := CellOuter64.decision_test sg heap measured baseG accG.realizes
  have decExec := front.trans gate
  unfold ControlGate64.cost at decExec
  rw [test] at decExec afterPC
  have decMem : (CellOuter64.decisionState sg).mem = sg.mem :=
    (ControlGate64.state_memory .equal .x2 .x0 (BitVec.ofNat 21 20) _).trans
      (CellTest64.state_memory CellImage64.lovaszTest sg)
  have decReg : ∀ r, r = .x29 ∨ r = .x30 → (CellOuter64.decisionState sg).getReg r = sg.getReg r := by
    intro r kept
    exact (ControlGate64.state_register .equal .x2 .x0 (BitVec.ofNat 21 20) _ r).trans
      (CellTest64.state_register CellImage64.lovaszTest sg r (by rcases kept with rfl | rfl <;> decide))
  have decRes : CellBody64.Result (w6Image cfg) tregs
      (if CellOuter64.negative measured then 2081 else 2077) heap sg (CellOuter64.decisionState sg) measured
      (CellOuter64.decisionSteps measured) (CellOuter64.decisionCycles measured) := by
    apply CellBody64.of_memory (realizes := accG.realizes) (memory := decMem) (registers := decReg)
    · by_cases take : CellOuter64.negative measured <;>
        simpa only [CellOuter64.decisionState, CellOuter64.decisionSteps, CellOuter64.decisionCycles,
          CellImage64.lovaszTest, CellIndex64.Index.block, CellIndex64.Scalar.block, List.length_singleton,
          take, not_true_eq_false, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true,
          ite_true, ite_false, Nat.reduceAdd] using decExec
    · by_cases take : CellOuter64.negative measured <;>
        simpa only [CellOuter64.decisionState, take, not_true_eq_false, not_false_eq_true, decide_true,
          decide_false, Bool.false_eq_true, ite_true, ite_false, Nat.reduceAdd] using afterPC
  have accTight := accG.trans decRes
  obtain ⟨hExtCps, hFrameOut⟩ := w6_lift_regions_cps (hs.tightRegions_sub hkp hp) accTight.execution
  have hpb := CapacityBudget.phase_bounds n row small (by unfold CapacityBudget.cutoff; omega)
  have hdecS : CellOuter64.decisionSteps measured ≤ 22 := by unfold CellOuter64.decisionSteps; split_ifs <;> omega
  have hdecC : CellOuter64.decisionCycles measured ≤ 22 := by unfold CellOuter64.decisionCycles; split_ifs <;> omega
  refine ⟨CellOuter64.decisionState sg, _, _,
    ⟨hExtCps, accTight.pc, accTight.realizes, accTight.controls, accTight.registers⟩, ?_, ?_, hFrameOut⟩
  · have hbud : 2 + sbS + 2 + sdS + 2 + sfS + sgS ≤ CellPhase64Execution.budget stepLimit (CellSizeColumn64Execution.budget stepLimit n) n row := by
      unfold CellPhase64Execution.budget; omega
    have hpb1 := hpb.1
    have hfin := hbud.trans hpb1
    have : 2 + sbS + 2 + sdS + 2 + sfS + sgS + CellOuter64.decisionSteps measured ≤ CapacityBudget.phaseCap + 22 := by omega
    exact this
  · have hbud : 2 + sbC + 2 + sdC + 2 + sfC + sgC ≤ CellPhase64Execution.budget cycleLimit (CellSizeColumn64Execution.budget cycleLimit n) n row := by
      unfold CellPhase64Execution.budget; omega
    have hpb2 := hpb.2
    have hfin := hbud.trans hpb2
    have : 2 + sbC + 2 + sdC + 2 + sfC + sgC + CellOuter64.decisionCycles measured ≤ CapacityBudget.phaseCap + 22 := by omega
    exact this

/-- Execute `call_2105` (`2081 → 2106`) on `w6Image cfg` when `CTRL_MODE = 3#64`,
peeling `w6_hook_2081_swap` (`12` steps) + `call_2105.block.tail` (`23` steps) + `CellInvoke64.copy`! -/
private theorem w6_call_2105_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (row : Nat) (values : Heap) (s : State)
    (pc : s.pc = pcAt 2081) (base : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hmode : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_MODE) = 3#64)
    (hrow : row < 1024)
    (storedPrev : s.getMem (slotAddress (w6Heap cfg p k a b) 11) = BitVec.ofNat 64 (row - 1))
    (realizes : Realizes s (w6Heap cfg p k a b) values)
    (hSafe0 : CellSafety64.CallSafe (.copy (CellSwap64.saved 0) (CellSwap64.determinant (row - 1))) values) :
    ∃ t steps cycles,
      CellCallChain64.Result (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) 2106 (w6Heap cfg p k a b) s t
        (CellPlan64.executeCall values (.copy (CellSwap64.saved 0) (CellSwap64.determinant (row - 1)))) steps cycles ∧
      steps ≤ CellImage64.call_2105.steps + CellImage64.call_2105.maxLeafBudget + 12 ∧
      cycles ≤ CellImage64.call_2105.cycles + CellImage64.call_2105.maxLeafBudget + 12 ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) := by
  let heap := w6Heap cfg p k a b
  let tregs := some (w6TightRegs cfg p k a b)
  let eregs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have space : heap + scratchBytes ≤ 2 ^ 64 := hf.2.2.2.2
  have access : CellPorts64.Access (w6Image cfg) tregs heap := w6_ports_tight hs hkp hp
  -- Step 1: `w6_hook_2081_swap` runs `2081 → 2082` producing literally `s1 = execInstrBr s (.LD .x21 .x29 88)`!
  let s1 := execInstrBr s (.LD .x21 .x29 (BitVec.ofNat 12 88))
  have cHook : Cps (w6Image cfg) eregs s s1 12 12 := w6_hook_2081_swap hs hkp hp s pc base hmode
  have hs1_mem : s1.mem = s.mem := rfl
  have hs1_pc : s1.pc = pcAt 2082 := by
    change s.pc + 4 = pcAt 2082; rw [pc]; exact pcAt_succ 2081
  -- Step 2: `call_2105.block.tail` (23 instrs at `2082..2104`) on `tregs`
  have hblk_eq : CellImage64.call_2105.block = .LD .x21 .x29 (BitVec.ofNat 12 88) :: CellImage64.call_2105.block.tail := by
    decide
  have htail_len : CellImage64.call_2105.block.tail.length = 23 := by decide
  have htail_adv : ∀ instr ∈ CellImage64.call_2105.block.tail, StraightExecution.Advances instr := by
    intro instr hm
    exact CellMachineCall64.setup_advances CellImage64.call_2105.setups instr
      (by change instr ∈ CellImage64.call_2105.block; rw [hblk_eq]; exact List.mem_cons_of_mem _ hm)
  have htail_code : ∀ i (hi : i < CellImage64.call_2105.block.tail.length),
      ((w6Image cfg).code[2082 + i]?).bind decodeInstruction = some (.base CellImage64.call_2105.block.tail[i]) := by
    intro i hi
    rw [w6_code_eq_of_unhooked cfg (unhooked_swap (by omega) (by omega))]
    have hfull := CellImage64.call_2105_site.setupCode (i + 1) (by
      have : CellImage64.call_2105.steps = 24 := rfl; omega)
    rw [show 2081 + (i + 1) = 2082 + i by omega] at hfull
    exact hfull.trans (congrArg (fun x => some (Instruction.base x)) (List.getElem_tail (l := CellImage64.call_2105.block) (i := i) _).symm)
  have hsafe_full : StraightExecution.Safe (w6Image cfg) tregs CellImage64.call_2105.block s :=
    CellMachineCall64.setup_safe CellImage64.call_2105.setups (w6Image cfg) tregs heap s base access
  rw [hblk_eq] at hsafe_full
  have hsafe_tail : StraightExecution.Safe (w6Image cfg) tregs CellImage64.call_2105.block.tail s1 := hsafe_full.2.2
  let sSetup := CellImage64.call_2105.prepared s
  have hsSetup_eq : WordArithmetic.runBlock CellImage64.call_2105.block.tail s1 = sSetup := by
    have hcons (hd : Instr) (tl : List Instr) (st : State) :
        WordArithmetic.runBlock (hd :: tl) st = WordArithmetic.runBlock tl (execInstrBr st hd) := rfl
    change WordArithmetic.runBlock CellImage64.call_2105.block.tail s1 =
      WordArithmetic.runBlock CellImage64.call_2105.block s
    rw [hblk_eq]
    exact (hcons _ _ s).symm
  have cTail : Cps (w6Image cfg) tregs s1 sSetup 23
      ((CellImage64.call_2105.block.tail.map (fun instr => instructionCycles (.base instr))).sum) := by
    intro fuel
    rw [← hsSetup_eq, ← htail_len]
    exact StraightExecution.block_at CellImage64.call_2105.block.tail htail_adv (w6Image cfg) 2082 (by decide)
      htail_code s1 hs1_pc fuel tregs hsafe_tail
  -- Step 3: `CellInvoke64.copy` at `caller = 2105` on `tregs`
  have hSetupPC : sSetup.pc = pcAt 2105 := by
    have := CellImage64.call_2105.prepared_pc s 2081 pc
    simpa only [show CellImage64.call_2105.steps = 24 from rfl] using this
  have hSetupMem : sSetup.mem = s.mem := CellImage64.call_2105.prepared_memory s
  have hSetupReal : Realizes sSetup heap values := realizes_of_memory realizes hSetupMem
  have hSetupX18 : sSetup.getReg .x18 = (CellSwap64.determinant (row - 1)).pointer heap := by
    have h := CellMachineCall64.prepared_copy_source ⟨.saved, .scalar (.literal 0)⟩
      ⟨.determinant, .scalar (.control ⟨11, by decide⟩ 0)⟩ s heap base
    have op1 : (⟨.determinant, .scalar (.control ⟨11, by decide⟩ 0)⟩ : Operand).cell s = CellSwap64.determinant (row - 1) := by
      have hv := CellOperand64Values.control_zero ⟨11, by decide⟩ s heap (row - 1) base storedPrev
      exact CellOperand64Values.scalar_cell .determinant (.control ⟨11, by decide⟩ 0) s (row - 1) (by omega) hv
    simpa only [CellImage64.call_2105, sSetup, op1] using h
  have hSetupX20 : sSetup.getReg .x20 = (CellSwap64.saved 0).pointer heap := by
    have h := CellImage64.call_2105.prepared_output s heap base
    have op0 : CellImage64.call_2105.target.cell s = CellSwap64.saved 0 :=
      CellOperand64Values.literal_cell .saved 0 (by decide) s
    simpa only [sSetup, op0] using h
  have haPlaced : (CellSwap64.determinant (row - 1)).placed := by change row - 1 < 1025; omega
  have htPlaced : (CellSwap64.saved 0).placed := by change 0 < 6; decide
  let cnt := Digit32Cell.usedLength sSetup ((CellSwap64.determinant (row - 1)).pointer heap)
  have hfits : cnt ≤ (CellSwap64.saved 0).kind.capacity := by
    have hv := (hSetupReal (CellSwap64.determinant (row - 1)) haPlaced).1.fits
    simpa [cnt, CellSwap64.determinant, CellSwap64.saved, CellLayout64.Kind.capacity] using hv
  have hst2105 : CellImage64.call_2105.steps = 24 := rfl
  rcases w6_transfer_call_code cfg (unhooked_swap (by omega) (by omega)) CellImage64.call_2105_site.leafCode with
    ⟨startCopy, offCopy, hlinkCopy, hbodyCopy⟩
  have hCopy := CellInvoke64.copy (w6Image cfg) tregs 2105 startCopy heap hlinkCopy.callerBound hlinkCopy.bounded offCopy
    hlinkCopy.callWord hlinkCopy.returnWord hbodyCopy sSetup hSetupPC hlinkCopy.lands
    values hSetupReal space access (CellSwap64.determinant (row - 1)) (CellSwap64.saved 0)
    haPlaced htPlaced hSetupX18 hSetupX20 cnt rfl hfits
  have hTailPlusCopy : Cps (w6Image cfg) tregs s1 _ _ _ := cTail.trans hCopy.execution
  obtain ⟨hLiftCps, hLiftFrame⟩ := w6_lift_regions_cps (hs.tightRegions_sub hkp hp) hTailPlusCopy
  have hTotalCps := cHook.trans hLiftCps
  have htail_cyc : (CellImage64.call_2105.block.tail.map (fun instr => instructionCycles (.base instr))).sum ≤
      CellImage64.call_2105.cycles := by decide
  have hcnt_le : cnt ≤ 35137 := hfits
  have hleaf_max : 6 * cnt + 8 ≤ CellImage64.call_2105.maxLeafBudget := by
    have hm : CellImage64.call_2105.maxLeafBudget = 6 * 35137 + 8 := rfl
    omega
  have hSetupReg : ∀ r, r = .x29 ∨ r = .x30 → sSetup.getReg r = s.getReg r := fun r hr =>
    CellImage64.call_2105.prepared_register s r hr
  refine ⟨_, _, _, ⟨hTotalCps, hCopy.pc, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [CellPlan64.executeCall, CellPlan64.Call.target, CellPlan64.Call.result] using hCopy.realizes
  · intro slot hslot
    have h1 := hCopy.controls slot hslot
    have h2 : sSetup.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot) := by
      simp [MachineState.getMem, hSetupMem]
    exact h1.trans h2
  · intro r hr
    exact (hCopy.registers r hr).trans (hSetupReg r hr)
  · have hsteps : CellImage64.call_2105.steps = 24 := rfl
    omega
  · omega
  · intro target hout
    exact (hLiftFrame target hout).trans (by simp [MachineState.getMem, hs1_mem])

/-- Execute full `CellSwap64` (`2081 → 2978`) on `w6Image cfg` under `some (w6ExtRegs cfg p k S a b)`
when `CTRL_MODE = 3#64`, with 100% preservation of all W6 extra scratch memory! -/
theorem w6_swap_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (n row : Nat) (values : Heap) (s : State)
    (pc : s.pc = pcAt 2081) (base : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hmode : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_MODE) = 3#64)
    (small : n ≤ 1024) (positive : 1 ≤ row) (inside : row < n)
    (storedRow : s.getMem (slotAddress (w6Heap cfg p k a b) 3) = BitVec.ofNat 64 row)
    (storedNext : s.getMem (slotAddress (w6Heap cfg p k a b) 10) = BitVec.ofNat 64 (row + 1))
    (storedPrev : s.getMem (slotAddress (w6Heap cfg p k a b) 11) = BitVec.ofNat 64 (row - 1))
    (storedN : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (realizes : Realizes s (w6Heap cfg p k a b) values)
    (safe : AllSafe (CellSwap64.plan n row) values) :
    ∃ t steps cycles,
      CellBody64.Result (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) 2978 (w6Heap cfg p k a b) s t
        (CellSwap64.state values n row) steps cycles ∧
      steps ≤ CapacityBudget.swapCap + 12 ∧
      cycles ≤ CapacityBudget.swapCap + 12 ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) := by
  let heap := w6Heap cfg p k a b
  let tregs := some (w6TightRegs cfg p k a b)
  let eregs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have space : heap + scratchBytes ≤ 2 ^ 64 := hf.2.2.2.2
  have access : CellPorts64.Access (w6Image cfg) tregs heap := w6_ports_tight hs hkp hp
  let prepared := CellSwap64.prepare values row
  let basisChanged := CellSwap64.coordinates prepared .basis row n
  let prefixChanged := CellSwap64.coordinates basisChanged .nu row (row - 1)
  let tailsChanged := CellSwap64.tails prefixChanged n row
  have parts : AllSafe (CellSwap64.prepareCalls row) values ∧
      AllSafe (CellSwap64.coordinateCalls .basis row n) prepared ∧
      AllSafe (CellSwap64.coordinateCalls .nu row (row - 1)) basisChanged ∧
      AllSafe (CellSwap64.tailCalls n row) prefixChanged ∧
      AllSafe [.copy (CellSwap64.determinant row) (CellSwap64.saved 4)] tailsChanged := by
    simpa only [CellSwap64.plan, allSafe_append, CellPlan64.executeCalls_append, and_assoc,
      CellSwap64.prepare, CellSwap64.coordinates, CellSwap64.tails,
      prepared, basisChanged, prefixChanged, tailsChanged] using safe
  -- 1a. Head of `swapPrepare` (`2081 → 2106`) via `w6_call_2105_at`
  let v0 := CellPlan64.executeCall values (.copy (CellSwap64.saved 0) (CellSwap64.determinant (row - 1)))
  have hSafeHead : CellSafety64.CallSafe (.copy (CellSwap64.saved 0) (CellSwap64.determinant (row - 1))) values :=
    parts.1.1
  obtain ⟨s0, s0S, s0C, r0, s0SB, s0CB, hFrame0⟩ := w6_call_2105_at hs hkp hp row values s pc base hmode
    (by omega) storedPrev realizes hSafeHead
  have base0 := (r0.registers .x29 (Or.inl rfl)).trans base
  -- 1b. Tail of `swapPrepare` (`2106 → 2358`) under `tregs`
  have hPrepTail : CellController64Calls.swapPrepare = CellImage64.call_2105 :: CellController64Calls.swapPrepare.tail := rfl
  have cPrep0 := CellController64Calls.swapPrepare_concrete s0 heap row base0 (by omega)
    ((r0.controls 3 (by decide)).trans storedRow)
    ((r0.controls 10 (by decide)).trans storedNext)
    ((r0.controls 11 (by decide)).trans storedPrev)
  have cPrepTail : physicalCalls CellController64Calls.swapPrepare.tail s0 = (CellSwap64.prepareCalls row).tail := by
    have h := congrArg List.tail cPrep0; exact h
  have hSitesTail : Sites (w6Image cfg) 2106 CellController64Calls.swapPrepare.tail :=
    w6_transfer_sites cfg (fun i h1 h2 => unhooked_swap (by omega) (by
      have : span CellController64Calls.swapPrepare.tail = 252 := rfl; omega))
      CellController64Calls.swapPrepare_sites.2
  obtain ⟨sa, saS, saC, rPrepTail, saSB, saCB⟩ := chain_at CellController64Calls.swapPrepare.tail (w6Image cfg) tregs
    2106 heap hSitesTail s0 r0.pc base0 v0 r0.realizes space access (by rw [cPrepTail]; exact parts.1.2)
  rw [cPrepTail] at rPrepTail
  have hvPrep : CellPlan64.executeCalls (CellSwap64.prepareCalls row).tail v0 = prepared := rfl
  rw [hvPrep] at rPrepTail
  have accA : CellBody64.Result (w6Image cfg) tregs 2358 heap s0 sa prepared saS saC :=
    CellBody64.Result.of_chain rPrepTail
  have baseA := (accA.registers .x29 (Or.inl rfl)).trans base0
  have stRowA := (accA.controls 3 (by decide)).trans ((r0.controls 3 (by decide)).trans storedRow)
  have stNextA := (accA.controls 10 (by decide)).trans ((r0.controls 10 (by decide)).trans storedNext)
  have stPrevA := (accA.controls 11 (by decide)).trans ((r0.controls 11 (by decide)).trans storedPrev)
  have stNA := (accA.controls 2 (by decide)).trans ((r0.controls 2 (by decide)).trans storedN)
  -- 2. Swap basis coordinates (`2358 → 2455`)
  have asgnA := CellControlAssign64.complete_at ⟨7, by decide⟩ (.literal 0) (w6Image cfg) tregs
    2358 heap (by decide)
    (w6_transfer_assign cfg (fun i h1 h2 => unhooked_swap (by omega) (by
      have : (CellControlAssign64.block ⟨7, by decide⟩ (.literal 0)).length = 2 := rfl; omega))
      CellImage64.assign_swap_basis_coordinates) sa accA.pc baseA prepared accA.realizes space access
  let sb := CellControlAssign64.state ⟨7, by decide⟩ (.literal 0) sa
  have accB := accA.trans (CellBody64.Result.of_assign asgnA (by decide))
  have baseB := (accB.registers .x29 (Or.inl rfl)).trans base0
  have inpB : Input sb heap 7 2 0 n := ⟨baseB, asgnA.assigned, (accB.controls 2 (by decide)).trans ((r0.controls 2 (by decide)).trans storedN)⟩
  have stRowB := (accB.controls 3 (by decide)).trans ((r0.controls 3 (by decide)).trans storedRow)
  have stPrevB := (accB.controls 11 (by decide)).trans ((r0.controls 11 (by decide)).trans storedPrev)
  have hsb_init : Realizes sb heap (CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.swapBasisPlan row l) prepared 0) :=
    accB.realizes
  obtain ⟨sc, scS, scC, runC, pcC, _, realC, persC, scSB, scCB⟩ :=
    CellPlanLoop64.run_at
      (w6_transfer_loop cfg (fun i h1 h2 => unhooked_swap (by omega) (by omega))
        (fun i h1 h2 => unhooked_swap (by omega) (by omega)) CellImage64.loop_swap_basis_coordinates)
      (ports _ _ heap 7 2 access space (by decide) (by decide) (by decide)) space
      (fun l => CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.swapBasisPlan row l) prepared l)
      sb 0 n (by omega) inpB hsb_init (by omega) accB.pc (fun l u active inv lInp ePC => by
        have v3 := (inv.persistent.controls 3 (by decide) (by simp)).trans stRowB
        have v11 := (inv.persistent.controls 11 (by decide) (by simp)).trans stPrevB
        have cSB := CellController64Calls.swapBasis_concrete u heap row l lInp.base (by omega) (by omega) v3 lInp.indexValue v11
        have hsf := CellSafeSequence64.range_step (CellSwap64.coordinateStep .basis row) prepared n l parts.2.1 active
        obtain ⟨v, sv, cv, rv, svB, cvB⟩ := chain_at CellController64Calls.swapBasis (w6Image cfg) tregs
          2364 heap (w6_transfer_sites cfg (fun i h1 h2 => unhooked_swap (by omega) (by
            have : span CellController64Calls.swapBasis = 87 := rfl; omega)) CellController64Calls.swapBasis_sites)
          u ePC lInp.base _ inv.realizes space access (by rw [cSB]; exact hsf)
        have hnx : CellPlan64.executeCalls (physicalCalls CellController64Calls.swapBasis u)
            (CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.swapBasisPlan row l) prepared l) =
            CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.swapBasisPlan row l) prepared (l + 1) := by
          rw [cSB]; exact (CellCoordinate64Execution.firstCalls_succ (fun l => CellController64Calls.swapBasisPlan row l) prepared l).symm
        rw [hnx] at rv
        exact ⟨v, sv, cv, rv, svB, cvB⟩)
  have hsb_eq : CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.swapBasisPlan row l) prepared n = basisChanged := by
    simp [basisChanged, CellSwap64.coordinates, CellSwap64.coordinateCalls, CellCoordinate64Execution.firstCalls]; rfl
  rw [hsb_eq] at realC
  have accC := accB.trans (CellBody64.Result.of_persistent runC pcC realC persC (by decide))
  have baseC := (accC.registers .x29 (Or.inl rfl)).trans base0
  -- 3. Swap nu prefix (`2455 → 2552`)
  have asgnC := CellControlAssign64.complete_at ⟨7, by decide⟩ (.literal 0) (w6Image cfg) tregs
    2455 heap (by decide)
    (w6_transfer_assign cfg (fun i h1 h2 => unhooked_swap (by omega) (by
      have : (CellControlAssign64.block ⟨7, by decide⟩ (.literal 0)).length = 2 := rfl; omega))
      CellImage64.assign_swap_nu_prefix) sc accC.pc baseC basisChanged accC.realizes space access
  let sd := CellControlAssign64.state ⟨7, by decide⟩ (.literal 0) sc
  have accD := accC.trans (CellBody64.Result.of_assign asgnC (by decide))
  have baseD := (accD.registers .x29 (Or.inl rfl)).trans base0
  have stRowD := (accD.controls 3 (by decide)).trans ((r0.controls 3 (by decide)).trans storedRow)
  have stPrevD := (accD.controls 11 (by decide)).trans ((r0.controls 11 (by decide)).trans storedPrev)
  have inpD : Input sd heap 7 11 0 (row - 1) := ⟨baseD, asgnC.assigned, stPrevD⟩
  have hsn_init : Realizes sd heap (CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.swapNuPlan row l) basisChanged 0) :=
    accD.realizes
  obtain ⟨se, seS, seC, runE, pcE, _, realE, persE, seSB, seCB⟩ :=
    CellPlanLoop64.run_at
      (w6_transfer_loop cfg (fun i h1 h2 => unhooked_swap (by omega) (by omega))
        (fun i h1 h2 => unhooked_swap (by omega) (by omega)) CellImage64.loop_swap_nu_prefix)
      (ports _ _ heap 7 11 access space (by decide) (by decide) (by decide)) space
      (fun l => CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.swapNuPlan row l) basisChanged l)
      sd 0 (row - 1) (by omega) inpD hsn_init (by omega) accD.pc (fun l u active inv lInp ePC => by
        have v3 := (inv.persistent.controls 3 (by decide) (by simp)).trans stRowD
        have v11 := (inv.persistent.controls 11 (by decide) (by simp)).trans stPrevD
        have cSN := CellController64Calls.swapNu_concrete u heap row l lInp.base (by omega) (by omega) v3 lInp.indexValue v11
        have hsf := CellSafeSequence64.range_step (CellSwap64.coordinateStep .nu row) basisChanged (row - 1) l parts.2.2.1 active
        obtain ⟨v, sv, cv, rv, svB, cvB⟩ := chain_at CellController64Calls.swapNu (w6Image cfg) tregs
          2461 heap (w6_transfer_sites cfg (fun i h1 h2 => unhooked_swap (by omega) (by
            have : span CellController64Calls.swapNu = 87 := rfl; omega)) CellController64Calls.swapNu_sites)
          u ePC lInp.base _ inv.realizes space access (by rw [cSN]; exact hsf)
        have hnx : CellPlan64.executeCalls (physicalCalls CellController64Calls.swapNu u)
            (CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.swapNuPlan row l) basisChanged l) =
            CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.swapNuPlan row l) basisChanged (l + 1) := by
          rw [cSN]; exact (CellCoordinate64Execution.firstCalls_succ (fun l => CellController64Calls.swapNuPlan row l) basisChanged l).symm
        rw [hnx] at rv
        exact ⟨v, sv, cv, rv, svB, cvB⟩)
  have hsn_eq : CellCoordinate64Execution.firstCalls (fun l => CellController64Calls.swapNuPlan row l) basisChanged (row - 1) = prefixChanged := by
    simp [prefixChanged, CellSwap64.coordinates, CellSwap64.coordinateCalls, CellCoordinate64Execution.firstCalls]; rfl
  rw [hsn_eq] at realE
  have accE := accD.trans (CellBody64.Result.of_persistent runE pcE realE persE (by decide))
  have baseE := (accE.registers .x29 (Or.inl rfl)).trans base0
  -- 4. Swap nu tail (`2552 → 2953`)
  have asgnE := CellControlAssign64.complete_at ⟨6, by decide⟩ (.control ⟨10, by decide⟩ 0) (w6Image cfg) tregs
    2552 heap (by decide)
    (w6_transfer_assign cfg (fun i h1 h2 => unhooked_swap (by omega) (by
      have : (CellControlAssign64.block ⟨6, by decide⟩ (.control ⟨10, by decide⟩ 0)).length = 2 := rfl; omega))
      CellImage64.assign_swap_nu_tail) se accE.pc baseE prefixChanged accE.realizes space access
  let sf := CellControlAssign64.state ⟨6, by decide⟩ (.control ⟨10, by decide⟩ 0) se
  have accF := accE.trans (CellBody64.Result.of_assign asgnE (by decide))
  have baseF := (accF.registers .x29 (Or.inl rfl)).trans base0
  have asgnF : sf.getMem (slotAddress heap 6) = BitVec.ofNat 64 (row + 1) :=
    asgnE.assigned.trans (CellOperand64Values.control_zero ⟨10, by decide⟩ se heap (row + 1) baseE
      ((accE.controls 10 (by decide)).trans ((r0.controls 10 (by decide)).trans storedNext)))
  have inpF : Input sf heap 6 2 (row + 1) n :=
    ⟨baseF, asgnF, (accF.controls 2 (by decide)).trans ((r0.controls 2 (by decide)).trans storedN)⟩
  have stRowF := (accF.controls 3 (by decide)).trans ((r0.controls 3 (by decide)).trans storedRow)
  have stPrevF := (accF.controls 11 (by decide)).trans ((r0.controls 11 (by decide)).trans storedPrev)
  have hst_init : Realizes sf heap (CellCoordinate64Execution.fromCalls (fun i => CellController64Calls.swapTailPlan i row) prefixChanged (row + 1) (row + 1)) := by
    simp only [CellCoordinate64Execution.fromCalls, Nat.sub_self, CellPlan64.executeCalls]
    exact accF.realizes
  obtain ⟨sg, sgS, sgC, runG, pcG, _, realG, persG, sgSB, sgCB⟩ :=
    CellPlanLoop64.run_from_at
      (w6_transfer_loop cfg (fun i h1 h2 => unhooked_swap (by omega) (by omega))
        (fun i h1 h2 => unhooked_swap (by omega) (by omega)) CellImage64.loop_swap_nu_tail)
      (ports _ _ heap 6 2 access space (by decide) (by decide) (by decide)) space
      (fun i => CellCoordinate64Execution.fromCalls (fun i => CellController64Calls.swapTailPlan i row) prefixChanged (row + 1) i)
      sf (row + 1) (n - (row + 1)) (by omega) inpF hst_init (by omega) accF.pc (fun i u lower active inv lInp ePC => by
        have v3 := (inv.persistent.controls 3 (by decide) (by simp)).trans stRowF
        have v11 := (inv.persistent.controls 11 (by decide) (by simp)).trans stPrevF
        have cST := CellController64Calls.swapTail_concrete u heap i row lInp.base (by omega) (by omega) v3 lInp.indexValue v11
        have hsf := CellSafeSequence64.rangeFrom_step (CellSwap64.tailStep row) prefixChanged (row + 1) (n - (row + 1)) i parts.2.2.2.1 lower (by omega)
        obtain ⟨v, sv, cv, rv, svB, cvB⟩ := chain_at CellController64Calls.swapTail (w6Image cfg) tregs
          2558 heap (w6_transfer_sites cfg (fun i h1 h2 => unhooked_swap (by omega) (by
            have : span CellController64Calls.swapTail = 391 := rfl; omega)) CellController64Calls.swapTail_sites)
          u ePC lInp.base _ inv.realizes space access (by rw [cST]; exact hsf)
        have hnx : CellPlan64.executeCalls (physicalCalls CellController64Calls.swapTail u)
            (CellCoordinate64Execution.fromCalls (fun i => CellController64Calls.swapTailPlan i row) prefixChanged (row + 1) i) =
            CellCoordinate64Execution.fromCalls (fun i => CellController64Calls.swapTailPlan i row) prefixChanged (row + 1) (i + 1) := by
          rw [cST]; exact (CellCoordinate64Execution.fromCalls_succ (fun i => CellController64Calls.swapTailPlan i row) prefixChanged (row + 1) i lower).symm
        rw [hnx] at rv
        exact ⟨v, sv, cv, rv, svB, cvB⟩)
  have hst_eq : CellCoordinate64Execution.fromCalls (fun i => CellController64Calls.swapTailPlan i row) prefixChanged (row + 1) n = tailsChanged := by
    simp [tailsChanged, CellSwap64.tails, CellSwap64.tailCalls, CellCoordinate64Execution.fromCalls]; rfl
  rw [hst_eq] at realG
  have accG := accF.trans (CellBody64.Result.of_persistent runG pcG realG persG (by decide))
  have baseG := (accG.registers .x29 (Or.inl rfl)).trans base0
  -- 5. Swap finish (`2953 → 2978`)
  have cFin := CellController64Calls.swapFinish_concrete sg heap row baseG (by omega)
    ((accG.controls 3 (by decide)).trans ((r0.controls 3 (by decide)).trans storedRow))
  obtain ⟨sh, shS, shC, rFin, shSB, shCB⟩ := chain_at CellController64Calls.swapFinish (w6Image cfg) tregs
    2953 heap (w6_transfer_sites cfg (fun i h1 h2 => unhooked_swap (by omega) (by
      have : span CellController64Calls.swapFinish = 25 := rfl; omega)) CellController64Calls.swapFinish_sites)
    sg accG.pc baseG tailsChanged accG.realizes space access (by rw [cFin]; exact parts.2.2.2.2)
  rw [cFin] at rFin
  have accTight := accG.trans (CellBody64.Result.of_chain rFin)
  have hfinHeap : CellPlan64.executeCalls (CellController64Calls.swapFinishPlan row) tailsChanged =
      CellSwap64.state values n row := by
    rw [CellSwap64.state_parts]; rfl
  rw [hfinHeap] at accTight
  obtain ⟨hLiftCps, hLiftFrame⟩ := w6_lift_regions_cps (hs.tightRegions_sub hkp hp) accTight.execution
  have hAllRes : CellBody64.Result (w6Image cfg) eregs 2978 heap s sh (CellSwap64.state values n row)
      (s0S + (saS + 2 + scS + 2 + seS + 2 + sgS + shS))
      (s0C + (saC + 2 + scC + 2 + seC + 2 + sgC + shC)) :=
    ⟨r0.execution.trans hLiftCps, accTight.pc, accTight.realizes,
      fun slot hmem => (accTight.controls slot hmem).trans (r0.controls slot (by
        simp only [CellBody64.slots, List.mem_cons, List.not_mem_nil, or_false] at hmem; omega)),
      fun reg hr => (accTight.registers reg hr).trans (r0.registers reg hr)⟩
  have hsb := CapacityBudget.swap_bounds n row small positive inside
  have hPrepS : CellImage64.call_2105.steps + CellImage64.call_2105.maxLeafBudget +
      stepLimit CellController64Calls.swapPrepare.tail = stepLimit CellController64Calls.swapPrepare := rfl
  have hPrepC : CellImage64.call_2105.cycles + CellImage64.call_2105.maxLeafBudget +
      cycleLimit CellController64Calls.swapPrepare.tail = cycleLimit CellController64Calls.swapPrepare := rfl
  refine ⟨sh, _, _, hAllRes, ?_, ?_, fun target hout => (hLiftFrame target hout).trans (hFrame0 target hout)⟩
  · have h1 : s0S + (saS + 2 + scS + 2 + seS + 2 + sgS + shS) ≤ CellSwap64Execution.budget stepLimit n row + 12 := by
      unfold CellSwap64Execution.budget; omega
    omega
  · have h1 : s0C + (saC + 2 + scC + 2 + seC + 2 + sgC + shC) ≤ CellSwap64Execution.budget cycleLimit n row + 12 := by
      unfold CellSwap64Execution.budget; omega
    omega

/-! ## Section 3: The Four `blkWrappers` Specs (`fn_call_init`, `fn_call_reduce_test`, `fn_call_swap`, `fn_call_hexlll`) -/

/-- Exact memory preservation outside a small set of `w6Ctrl` words (for W6 extra scratch!). -/
def W6ExtraPreservedExcept (heap : Nat) (s t : State) (changed : List Nat) : Prop :=
  ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 → (∀ c ∈ changed, off ≠ c * 8) →
    t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)

theorem w6Addr_ne_of_off_ne {heap o1 o2 : Nat} (h1 : o1 + 8 ≤ W6_EXTRA_BYTES)
    (h2 : o2 + 8 ≤ W6_EXTRA_BYTES) (hne : o1 ≠ o2) (hspace : heap + w6TotalScratchBytes ≤ 2 ^ 64) :
    w6Addr heap o1 ≠ w6Addr heap o2 := by
  intro heq
  have htot : w6TotalScratchBytes = W6_BASE_OFF + W6_EXTRA_BYTES := rfl
  have hlt1 : heap + W6_BASE_OFF + o1 < 2 ^ 64 := by omega
  have hlt2 : heap + W6_BASE_OFF + o2 < 2 ^ 64 := by omega
  have hnat := congrArg BitVec.toNat heq
  unfold w6Addr at hnat
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hnat
  omega

theorem w6Addr_ne_slot {heap off slot : Nat} (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hslot : slot < 64)
    (hspace : heap + w6TotalScratchBytes ≤ 2 ^ 64) :
    w6Addr heap off ≠ slotAddress heap slot := by
  intro heq
  have htot : w6TotalScratchBytes = W6_BASE_OFF + W6_EXTRA_BYTES := rfl
  have hbase : W6_BASE_OFF = 297132359760 := rfl
  have hlt1 : heap + W6_BASE_OFF + off < 2 ^ 64 := by omega
  have hlt2 : heap + 8 * slot < 2 ^ 64 := by omega
  have hnat := congrArg BitVec.toNat heq
  unfold w6Addr slotAddress at hnat
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hnat
  omega

theorem w6CtrlAddr_eq (heap idx : Nat) : w6CtrlAddr heap idx = w6Addr heap (idx * 8) := by
  unfold w6CtrlAddr W6_CTRL_OFF; simp only [Nat.zero_add]

theorem w6CtrlAddr_ne_slot {heap idx slot : Nat} (hidx : idx < 64) (hslot : slot < 64)
    (hspace : heap + w6TotalScratchBytes ≤ 2 ^ 64) :
    w6CtrlAddr heap idx ≠ slotAddress heap slot := by
  rw [w6CtrlAddr_eq]
  exact w6Addr_ne_slot (by have := w6_extra_bytes_val; omega) hslot hspace

theorem w6CtrlAddr_ne_of_off_ne {heap off idx : Nat} (hoff : off + 8 ≤ W6_EXTRA_BYTES)
    (hidx : idx < 64) (hne : off ≠ idx * 8) (hspace : heap + w6TotalScratchBytes ≤ 2 ^ 64) :
    w6Addr heap off ≠ w6CtrlAddr heap idx := by
  rw [w6CtrlAddr_eq]
  exact w6Addr_ne_of_off_ne hoff (by have := w6_extra_bytes_val; omega) hne hspace

theorem realizes_setMem_w6Addr {s : State} {heap off : Nat} {values : Heap} (v : Word)
    (hreal : Realizes s heap values) (hoff : off + 8 ≤ W6_EXTRA_BYTES)
    (hspace : heap + w6TotalScratchBytes ≤ 2 ^ 64) :
    Realizes (s.setMem (w6Addr heap off) v) heap values := by
  have htot : w6TotalScratchBytes = W6_BASE_OFF + W6_EXTRA_BYTES := rfl
  have hsc : heap + scratchBytes ≤ 2 ^ 64 := by unfold W6_BASE_OFF at htot; omega
  have hbase : W6_BASE_OFF = scratchBytes := rfl
  have haddr_ge : heap + scratchBytes ≤ (w6Addr heap off).toNat := by
    unfold w6Addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  intro cell placed
  have hne : ∀ idx, idx < cell.kind.capacity + 2 → cell.wordAddress heap idx ≠ w6Addr heap off := by
    intro idx hidx heq
    have hn := cell.word_nat heap placed hsc idx hidx
    have hb := cell.bounds placed
    have hto := congrArg BitVec.toNat heq
    rw [hn] at hto
    unfold CellLayout64.Cell.finish CellLayout64.Kind.stride at hb
    omega
  have heq_words : ∀ addr, (∃ idx, idx < cell.kind.capacity + 2 ∧ addr = cell.wordAddress heap idx) →
      (s.setMem (w6Addr heap off) v).getMem addr = s.getMem addr := by
    rintro addr ⟨idx, hidx, rfl⟩
    exact getMem_setMem_ne s _ _ v (hne idx hidx)
  have hcell := hreal cell placed
  have hlen_eq : (s.setMem (w6Addr heap off) v).getMem (cell.pointer heap - 16) = s.getMem (cell.pointer heap - 16) := by
    apply heq_words; exact ⟨0, by omega, by rw [← cell.word_header]; simp [Digit32MemorySplice.atOffset]⟩
  have hsgn_eq : (s.setMem (w6Addr heap off) v).getMem (cell.pointer heap - 8) = s.getMem (cell.pointer heap - 8) := by
    apply heq_words; refine ⟨1, by omega, ?_⟩
    rw [← cell.word_header, Digit32MemorySplice.atOffset, cell.header_pointer, Cell.pointer]
    apply BitVec.eq_of_toNat_eq
    have hb := cell.bounds placed; unfold CellLayout64.Cell.finish CellLayout64.Kind.stride at hb
    simp [BitVec.toNat_sub, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : heap + cell.offset + 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : heap + cell.offset < 2 ^ 64)]; omega
  have hused_eq : Digit32Cell.usedLength (s.setMem (w6Addr heap off) v) (cell.pointer heap) =
      Digit32Cell.usedLength s (cell.pointer heap) := by
    unfold Digit32Cell.usedLength; rw [hlen_eq]
  have hsgn_b : Digit32Cell.sign (s.setMem (w6Addr heap off) v) (cell.pointer heap) =
      Digit32Cell.sign s (cell.pointer heap) := by
    unfold Digit32Cell.sign; rw [hsgn_eq]
  have hdig_eq : ∀ i, i < cell.kind.capacity →
      (s.setMem (w6Addr heap off) v).getMem (cell.pointer heap + BitVec.ofNat 64 (8 * i)) =
      s.getMem (cell.pointer heap + BitVec.ofNat 64 (8 * i)) := fun i hi => by
    apply heq_words; refine ⟨i + 2, by omega, ?_⟩
    have hwd := cell.word_digit heap i
    simpa only [Digit32MemorySplice.atOffset, Nat.mul_comm 8 i] using hwd
  have hread_eq : ∀ c baseOff, baseOff + c ≤ cell.kind.capacity →
      (s.setMem (w6Addr heap off) v).readWords (cell.pointer heap + BitVec.ofNat 64 (8 * baseOff)) c =
      s.readWords (cell.pointer heap + BitVec.ofNat 64 (8 * baseOff)) c := by
    intro c
    induction c with
    | zero => intro _ _; rfl
    | succ c ih =>
      intro baseOff hle
      unfold MachineState.readWords
      rw [hdig_eq baseOff (by omega)]
      congr 1
      have hnxt : cell.pointer heap + BitVec.ofNat 64 (8 * baseOff) + 8 =
          cell.pointer heap + BitVec.ofNat 64 (8 * (baseOff + 1)) := by
        rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
        have hmul : 8 * baseOff + 8 = 8 * (baseOff + 1) := by omega
        rw [hmul]
      rw [hnxt]; exact ih (baseOff + 1) (by omega)
  have hws_eq : Digit32Cell.words (s.setMem (w6Addr heap off) v) (cell.pointer heap) =
      Digit32Cell.words s (cell.pointer heap) := by
    unfold Digit32Cell.words
    rw [hused_eq]
    have h0 : cell.pointer heap = cell.pointer heap + BitVec.ofNat 64 (8 * 0) := by simp
    conv_lhs => rw [h0]
    conv_rhs => rw [h0]
    exact hread_eq _ 0 (by simpa using hcell.1.fits)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hused_eq]; exact hcell.1.positive
  · rw [hused_eq]; exact hcell.1.fits
  · rw [hws_eq]; exact hcell.1.digits
  · rw [hws_eq]; exact hcell.1.canonical
  · rw [hsgn_eq]; exact hcell.1.signBit
  · unfold CellHeap64.value Digit32Cell.value; rw [hsgn_b, hws_eq]; exact hcell.2

theorem realizes_setMem_w6Ctrl {s : State} {heap idx : Nat} {values : Heap} {v : Word}
    (hreal : Realizes s heap values) (hidx : idx < 64)
    (hspace : heap + w6TotalScratchBytes ≤ 2 ^ 64) :
    Realizes (s.setMem (w6CtrlAddr heap idx) v) heap values := by
  rw [w6CtrlAddr_eq]
  exact realizes_setMem_w6Addr v hreal (by have := w6_extra_bytes_val; omega) hspace

theorem realizes_setMem_slot {s : State} {heap slot : Nat} {values : Heap} (v : Word)
    (hreal : Realizes s heap values) (hslot : slot < 64) (hspace : heap + scratchBytes ≤ 2 ^ 64) :
    Realizes (s.setMem (slotAddress heap slot) v) heap values :=
  CellIo64.Loops.stored_realizes (t := s.setMem (slotAddress heap slot) v) rfl hspace hslot hreal

/-- Complete execution spec for `fn_call_init` (`LBL_fn_call_init = 3641`). -/
theorem w6_call_init_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (n : Nat) (values : Heap) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_call_init)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hsmall : n ≤ 1024)
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hsafe : AllSafe ((Initializer64.plan n).map liftCall) values) :
    ∃ t steps cycles,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t (w6Heap cfg p k a b) (executeCalls ((Initializer64.plan n).map liftCall) values) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress (w6Heap cfg p k a b) slot) = s.getMem (slotAddress (w6Heap cfg p k a b) slot)) ∧
      W6ExtraPreservedExcept (w6Heap cfg p k a b) s t [CTRL_MODE, CTRL_RET_PC] ∧
      steps ≤ CapacityBudget.initCap + 19 ∧
      cycles ≤ CapacityBudget.initCap + 19 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hretA := w6_ctrl_addr_eq heap CTRL_RET_PC (by decide)
  have hmodA := w6_ctrl_addr_eq heap CTRL_MODE (by decide)
  -- 4-instr wrapper entry (`3641..3644` -> `337`)
  have c0 := w6_step_sd (regions := regs) (by decide) .x28 .x1 _ (w6_code_wrappers_at cfg 3641 0 rfl (by decide) _ rfl)
    s hpc (addr := w6CtrlAddr heap CTRL_RET_PC) (val := retPC) (by rw [hx28]; exact hretA)
    (hs.w6_rw hkp hp (off := CTRL_RET_PC * 8) (by decide) (by decide)) hx1
  let s1 := s.setMem (w6CtrlAddr heap CTRL_RET_PC) retPC
  have c1 := w6_step_addi (regions := regs) (by decide) .x2 .x0 _ (w6_code_wrappers_at cfg 3642 1 rfl (by decide) _ rfl)
    (s1.setPC (pcAt 3642)) rfl (val := 1#64) (by rw [getReg_x0]; decide)
  have c2 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _ (w6_code_wrappers_at cfg 3643 2 rfl (by decide) _ rfl)
    ((s1.setReg .x2 1#64).setPC (pcAt 3643)) rfl (addr := w6CtrlAddr heap CTRL_MODE) (val := 1#64)
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, hx28]; exact hmodA)
    (hs.w6_rw hkp hp (off := CTRL_MODE * 8) (by decide) (by decide))
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
  let s3 := (s1.setReg .x2 1#64).setMem (w6CtrlAddr heap CTRL_MODE) 1#64
  have c3 := w6_step_jal_x0 (regions := regs) (target := 337) (by decide) (BitVec.ofNat 21 2083924)
    (w6_code_wrappers_at cfg 3644 3 rfl (by decide) _ rfl) (s3.setPC (pcAt 3644)) rfl (by decide)
  have cPre : Cps (w6Image cfg) regs s (s3.setPC (pcAt 337)) 4 4 := by
    have p1 := cps_chain c0 c1 (by rfl)
    have p2 := cps_chain p1 c2 (by rw [setPC_setReg_comm, setPC_overwrite])
    exact cps_finish (cps_chain p2 c3 (by rw [setPC_setMem_comm, setPC_overwrite])) (by rw [setPC_overwrite]) rfl rfl
  let sInit := s3.setPC (pcAt 337)
  have h1 := realizes_setMem_w6Addr retPC hreal (off := CTRL_RET_PC * 8) (by decide) hf.2.2.2.1
  have hsInit_real : Realizes sInit heap values := by
    have r1 : Realizes s1 heap values := by rw [w6CtrlAddr_eq] at *; exact h1
    have r2 : Realizes (s1.setReg .x2 1#64) heap values := realizes_of_memory r1 (mem_setReg_eq _ _ _)
    have r3 : Realizes s3 heap values := by
      change Realizes ((s1.setReg .x2 1#64).setMem (w6CtrlAddr heap CTRL_MODE) 1#64) heap values
      rw [w6CtrlAddr_eq]; exact realizes_setMem_w6Addr 1#64 r2 (off := CTRL_MODE * 8) (by decide) hf.2.2.2.1
    exact realizes_of_memory r3 (mem_setPC _ _)
  have hsInit_slot2 : sInit.getMem (slotAddress heap 2) = BitVec.ofNat 64 n := by
    have hne1 := (w6CtrlAddr_ne_slot (idx := CTRL_MODE) (slot := 2) (by decide) (by decide) hf.2.2.2.1).symm
    have hne2 := (w6CtrlAddr_ne_slot (idx := CTRL_RET_PC) (slot := 2) (by decide) (by decide) hf.2.2.2.1).symm
    simp only [sInit, s3, s1, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ hne1, getMem_setReg, getMem_setMem_ne _ _ _ _ hne2]; exact hslot2
  obtain ⟨u, iS, iC, iRes⟩ := CellInitExecution64.initializer_at (some (w6TightRegs cfg p k a b))
    sInit heap n hsmall rfl hx29 hsInit_slot2 values hsInit_real hf.2.2.2.2 (hs.tight_ports hkp hp) hsafe
  obtain ⟨cInit, hFrameInit⟩ := w6_transport_init hs hkp hp iRes.execution iRes.pc
  have hu29 : u.getReg .x29 = BitVec.ofNat 64 heap := (iRes.persistent.registers .x29 (Or.inl rfl)).trans hx29
  have hmode_u : u.getMem (w6CtrlAddr heap CTRL_MODE) = 1#64 := by
    have hout := w6_addr_outside (off := CTRL_MODE * 8) (by decide) (by decide) hf.2.2.2.1
    rw [w6CtrlAddr_eq, hFrameInit _ hout, ← w6CtrlAddr_eq]
    simp only [sInit, s3, getMem_setPC]; exact MachineState.getMem_setMem_eq
  have hret_u : u.getMem (w6CtrlAddr heap CTRL_RET_PC) = retPC := by
    have hout := w6_addr_outside (off := CTRL_RET_PC * 8) (by decide) (by decide) hf.2.2.2.1
    have hne := w6_ctrl_ne (heap := heap) (i := CTRL_RET_PC) (j := CTRL_MODE) (by decide) (by decide) (by decide) hf.2.2.2.1
    rw [w6CtrlAddr_eq, hFrameInit _ hout, ← w6CtrlAddr_eq]
    simp only [sInit, s3, s1, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ hne, getMem_setReg]; exact MachineState.getMem_setMem_eq
  have cRet := w6_hook_988_ret hs hkp hp u iRes.pc hu29 hmode_u (by decide) hret_u hret_even
  have hbnd := CapacityBudget.init_bounds n hsmall
  refine ⟨_, _, _, (cPre.trans cInit).trans cRet, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  · simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu29
  · simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    exact (iRes.persistent.registers .x30 (Or.inr rfl))
  · exact realizes_of_memory iRes.realizes (by simp [MachineState.setPC, MachineState.setReg])
  · intro slot hmem
    have hsl : slot < 64 ∧ slot ∉ ([6, 5, 7, 9, 8] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢; omega
    have h1 := iRes.persistent.controls slot hsl.1 hsl.2
    have hne1 := (w6CtrlAddr_ne_slot (idx := CTRL_MODE) (by decide) hsl.1 hf.2.2.2.1).symm
    have hne2 := (w6CtrlAddr_ne_slot (idx := CTRL_RET_PC) (by decide) hsl.1 hf.2.2.2.1).symm
    simpa only [getMem_setPC, getMem_setReg] using h1.trans (by
      simp only [sInit, s3, s1, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ hne1, getMem_setReg, getMem_setMem_ne _ _ _ _ hne2])
  · intro off hoff hal hnc
    have hout := w6_addr_outside hoff hal hf.2.2.2.1
    have h1 := hFrameInit (w6Addr heap off) hout
    have hneM := w6Addr_ne_of_off_ne hoff (by decide : CTRL_MODE * 8 + 8 ≤ W6_EXTRA_BYTES) (hnc CTRL_MODE (by simp)) hf.2.2.2.1
    have hneR := w6Addr_ne_of_off_ne hoff (by decide : CTRL_RET_PC * 8 + 8 ≤ W6_EXTRA_BYTES) (hnc CTRL_RET_PC (by simp)) hf.2.2.2.1
    simpa only [getMem_setPC, getMem_setReg] using h1.trans (by
      simp only [sInit, s3, s1, getMem_setPC, w6CtrlAddr_eq]; rw [getMem_setMem_ne _ _ _ _ hneM, getMem_setReg, getMem_setMem_ne _ _ _ _ hneR])
  · have := iRes.steps_bound.trans hbnd.1; omega
  · have := iRes.cycles_bound.trans hbnd.2; omega

/-- Complete execution spec for `fn_call_reduce_test(x10 = row)` (`LBL_fn_call_reduce_test = 3645`). -/
theorem w6_call_reduce_test_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (n row : Nat) (values : Heap) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_call_reduce_test)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 row)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hsmall : n ≤ 1024) (hpos : 1 ≤ row) (hinside : row < n)
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hsafe : AllSafe (CellPhaseSafety64.phaseCalls values n row) values)
    (hlovSafe : AllSafe (CellLovasz64.plan row) (CellReductionRow64.phase values n row)) :
    ∃ t steps cycles,
      let measured := CellLovasz64.state (CellReductionRow64.phase values n row) row
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t (w6Heap cfg p k a b) measured ∧
      t.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_LOVASZ_RES) = (if CellOuter64.negative measured then 1#64 else 0#64) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress (w6Heap cfg p k a b) slot) = s.getMem (slotAddress (w6Heap cfg p k a b) slot)) ∧
      W6ExtraPreservedExcept (w6Heap cfg p k a b) s t [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] ∧
      steps ≤ CapacityBudget.phaseCap + 50 ∧
      cycles ≤ CapacityBudget.phaseCap + 50 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hretA := w6_ctrl_addr_eq heap CTRL_RET_PC (by decide)
  have hmodA := w6_ctrl_addr_eq heap CTRL_MODE (by decide)
  have hs3A := w6_slot_addr_eq heap 3 (by decide)
  have hs10A := w6_slot_addr_eq heap 10 (by decide)
  have hs11A := w6_slot_addr_eq heap 11 (by decide)
  have hrow1 : BitVec.ofNat 64 row + signExtend12 (BitVec.ofNat 12 1) = BitVec.ofNat 64 (row + 1) := by
    rw [signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add]
  have hrowm1 : BitVec.ofNat 64 row + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (row - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hsgn : signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
    rw [hsgn, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hlt1 : row < 2 ^ 64 := by omega
    have hlt2 : row - 1 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 < 2 ^ 64), Nat.mod_eq_of_lt hlt2]
    have hrew : row + (2 ^ 64 - 1) = (row - 1) + 2 ^ 64 := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
  -- 9-instr prologue `3645..3653` → `1012`
  have c0 := w6_step_sd (regions := regs) (by decide) .x28 .x1 _ (w6_code_wrappers_at cfg 3645 4 rfl (by decide) _ rfl)
    s hpc (addr := w6CtrlAddr heap CTRL_RET_PC) (val := retPC) (by rw [hx28]; exact hretA)
    (hs.w6_rw hkp hp (off := CTRL_RET_PC * 8) (by decide) (by decide)) hx1
  let s1 := s.setMem (w6CtrlAddr heap CTRL_RET_PC) retPC
  have c1 := w6_step_sd (regions := regs) (by decide) .x29 .x10 _ (w6_code_wrappers_at cfg 3646 5 rfl (by decide) _ rfl)
    (s1.setPC (pcAt 3646)) rfl (addr := slotAddress heap 3) (val := BitVec.ofNat 64 row)
    (by rw [getReg_setPC, getReg_setMem, hx29]; exact hs3A) (hs.slot_rw hkp hp (by decide)) hx10
  let s2 := s1.setMem (slotAddress heap 3) (BitVec.ofNat 64 row)
  have c2 := w6_step_addi (regions := regs) (by decide) .x2 .x10 _ (w6_code_wrappers_at cfg 3647 6 rfl (by decide) _ rfl)
    (s2.setPC (pcAt 3647)) rfl (val := BitVec.ofNat 64 (row + 1)) (by rw [getReg_setPC, getReg_setMem, getReg_setMem, hx10]; exact hrow1)
  have c3 := w6_step_sd (regions := regs) (by decide) .x29 .x2 _ (w6_code_wrappers_at cfg 3648 7 rfl (by decide) _ rfl)
    ((s2.setReg .x2 (BitVec.ofNat 64 (row + 1))).setPC (pcAt 3648)) rfl (addr := slotAddress heap 10) (val := BitVec.ofNat 64 (row + 1))
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, getReg_setMem, hx29]; exact hs10A)
    (hs.slot_rw hkp hp (by decide)) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
  let s4 := (s2.setReg .x2 (BitVec.ofNat 64 (row + 1))).setMem (slotAddress heap 10) (BitVec.ofNat 64 (row + 1))
  have c4 := w6_step_addi (regions := regs) (by decide) .x2 .x10 _ (w6_code_wrappers_at cfg 3649 8 rfl (by decide) _ rfl)
    (s4.setPC (pcAt 3649)) rfl (val := BitVec.ofNat 64 (row - 1))
    (by rw [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, getReg_setMem, hx10]; exact hrowm1)
  have c5 := w6_step_sd (regions := regs) (by decide) .x29 .x2 _ (w6_code_wrappers_at cfg 3650 9 rfl (by decide) _ rfl)
    ((s4.setReg .x2 (BitVec.ofNat 64 (row - 1))).setPC (pcAt 3650)) rfl (addr := slotAddress heap 11) (val := BitVec.ofNat 64 (row - 1))
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, getReg_setReg_ne _ _ _ (by decide),
      getReg_setMem, getReg_setMem, hx29]; exact hs11A)
    (hs.slot_rw hkp hp (by decide)) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
  let s6 := (s4.setReg .x2 (BitVec.ofNat 64 (row - 1))).setMem (slotAddress heap 11) (BitVec.ofNat 64 (row - 1))
  have c6 := w6_step_addi (regions := regs) (by decide) .x2 .x0 _ (w6_code_wrappers_at cfg 3651 10 rfl (by decide) _ rfl)
    (s6.setPC (pcAt 3651)) rfl (val := 2#64) (by rw [getReg_x0]; decide)
  have c7 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _ (w6_code_wrappers_at cfg 3652 11 rfl (by decide) _ rfl)
    ((s6.setReg .x2 2#64).setPC (pcAt 3652)) rfl (addr := w6CtrlAddr heap CTRL_MODE) (val := 2#64)
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, getReg_setReg_ne _ _ _ (by decide),
      getReg_setMem, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, getReg_setMem, hx28]; exact hmodA)
    (hs.w6_rw hkp hp (off := CTRL_MODE * 8) (by decide) (by decide)) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
  let s8 := (s6.setReg .x2 2#64).setMem (w6CtrlAddr heap CTRL_MODE) 2#64
  have c8 := w6_step_jal_x0 (regions := regs) (target := 1012) (by decide) (BitVec.ofNat 21 2086588)
    (w6_code_wrappers_at cfg 3653 12 rfl (by decide) _ rfl) (s8.setPC (pcAt 3653)) rfl (by decide)
  let sEnt := s8.setPC (pcAt 1012)
  have cPre : Cps (w6Image cfg) regs s sEnt 9 9 := by
    have p1 := cps_chain c0 c1 (by rfl)
    have p2 := cps_chain p1 c2 (by rw [setPC_setMem_comm, setPC_overwrite])
    have p3 := cps_chain p2 c3 (by rw [setPC_setReg_comm, setPC_overwrite])
    have p4 := cps_chain p3 c4 (by rw [setPC_setMem_comm, setPC_overwrite])
    have p5 := cps_chain p4 c5 (by rw [setPC_setReg_comm, setPC_overwrite])
    have p6 := cps_chain p5 c6 (by rw [setPC_setMem_comm, setPC_overwrite])
    have p7 := cps_chain p6 c7 (by rw [setPC_setReg_comm, setPC_overwrite])
    exact cps_finish (cps_chain p7 c8 (by rw [setPC_setMem_comm, setPC_overwrite])) (by rw [setPC_overwrite]) rfl rfl
  -- Verify `sEnt` preconditions for `w6_phase_dec_at`
  have hsEnt_29 : sEnt.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [sEnt, s8, s6, s4, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx29
  have hsEnt_30 : sEnt.getReg .x30 = s.getReg .x30 := by
    simp only [sEnt, s8, s6, s4, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hsEnt_real : Realizes sEnt heap values := by
    have r1 : Realizes s1 heap values := by
      change Realizes (s.setMem (w6CtrlAddr heap CTRL_RET_PC) retPC) heap values
      rw [w6CtrlAddr_eq]; exact realizes_setMem_w6Addr retPC hreal (off := CTRL_RET_PC * 8) (by decide) hf.2.2.2.1
    have r2 := realizes_setMem_slot (BitVec.ofNat 64 row) r1 (by decide : 3 < 64) hf.2.2.2.2
    have r3 := realizes_setMem_slot (BitVec.ofNat 64 (row + 1)) (realizes_of_memory r2 (mem_setReg_eq s2 .x2 (BitVec.ofNat 64 (row + 1)))) (by decide : 10 < 64) hf.2.2.2.2
    have r4 := realizes_setMem_slot (BitVec.ofNat 64 (row - 1)) (realizes_of_memory r3 (mem_setReg_eq s4 .x2 (BitVec.ofNat 64 (row - 1)))) (by decide : 11 < 64) hf.2.2.2.2
    have r5 : Realizes s8 heap values := by
      change Realizes ((s6.setReg .x2 2#64).setMem (w6CtrlAddr heap CTRL_MODE) 2#64) heap values
      rw [w6CtrlAddr_eq]; exact realizes_setMem_w6Addr 2#64 (realizes_of_memory r4 (mem_setReg_eq s6 .x2 2#64)) (off := CTRL_MODE * 8) (by decide) hf.2.2.2.1
    exact realizes_of_memory r5 (mem_setPC _ _)
  have hsEnt_s3 : sEnt.getMem (slotAddress heap 3) = BitVec.ofNat 64 row := by
    simp only [sEnt, s8, s6, s4, s2, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_MODE) (by decide) (by decide) hf.2.2.2.1).symm, getMem_setReg,
      getMem_setMem_ne _ _ _ _ (CellControl64.slots_apart heap 3 11 hf.2.2.2.2 (by decide) (by decide) (by decide)), getMem_setReg,
      getMem_setMem_ne _ _ _ _ (CellControl64.slots_apart heap 3 10 hf.2.2.2.2 (by decide) (by decide) (by decide)), getMem_setReg]
    exact MachineState.getMem_setMem_eq
  have hsEnt_s10 : sEnt.getMem (slotAddress heap 10) = BitVec.ofNat 64 (row + 1) := by
    simp only [sEnt, s8, s6, s4, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_MODE) (by decide) (by decide) hf.2.2.2.1).symm, getMem_setReg,
      getMem_setMem_ne _ _ _ _ (CellControl64.slots_apart heap 10 11 hf.2.2.2.2 (by decide) (by decide) (by decide)), getMem_setReg]
    exact MachineState.getMem_setMem_eq
  have hsEnt_s11 : sEnt.getMem (slotAddress heap 11) = BitVec.ofNat 64 (row - 1) := by
    simp only [sEnt, s8, s6, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_MODE) (by decide) (by decide) hf.2.2.2.1).symm, getMem_setReg]
    exact MachineState.getMem_setMem_eq
  have hsEnt_slot_kept : ∀ slot ∈ ([0, 1, 2] : List Nat), sEnt.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot) := by
    intro slot hmem
    have hsl : slot < 64 ∧ slot ≠ 3 ∧ slot ≠ 10 ∧ slot ≠ 11 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    simp only [sEnt, s8, s6, s4, s2, s1, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_MODE) (by decide) hsl.1 hf.2.2.2.1).symm, getMem_setReg,
      getMem_setMem_ne _ _ _ _ (CellControl64.slots_apart heap slot 11 hf.2.2.2.2 hsl.1 (by decide) hsl.2.2.2), getMem_setReg,
      getMem_setMem_ne _ _ _ _ (CellControl64.slots_apart heap slot 10 hf.2.2.2.2 hsl.1 (by decide) hsl.2.2.1), getMem_setReg,
      getMem_setMem_ne _ _ _ _ (CellControl64.slots_apart heap slot 3 hf.2.2.2.2 hsl.1 (by decide) hsl.2.1),
      getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_RET_PC) (by decide) hsl.1 hf.2.2.2.1).symm]
  have hsEnt_s2 : sEnt.getMem (slotAddress heap 2) = BitVec.ofNat 64 n :=
    (hsEnt_slot_kept 2 (by simp)).trans hslot2
  obtain ⟨u, uS, uC, uRes, uSB, uCB, uFrame⟩ := w6_phase_dec_at hs hkp hp n row values sEnt rfl hsEnt_29
    hsmall hinside hsEnt_s3 hsEnt_s10 hsEnt_s11 hsEnt_s2 hsEnt_real hsafe hlovSafe
  let measured := CellLovasz64.state (CellReductionRow64.phase values n row) row
  have hu29 : u.getReg .x29 = BitVec.ofNat 64 heap := (uRes.registers .x29 (Or.inl rfl)).trans hsEnt_29
  have hu30 : u.getReg .x30 = s.getReg .x30 := (uRes.registers .x30 (Or.inr rfl)).trans hsEnt_30
  have hu_mode : u.getMem (w6CtrlAddr heap CTRL_MODE) = 2#64 := by
    rw [w6CtrlAddr_eq, uFrame _ (w6_addr_outside (off := CTRL_MODE * 8) (by decide) (by decide) hf.2.2.2.1), ← w6CtrlAddr_eq]
    simp only [sEnt, s8, getMem_setPC]; exact MachineState.getMem_setMem_eq
  have hu_ret : u.getMem (w6CtrlAddr heap CTRL_RET_PC) = retPC := by
    rw [w6CtrlAddr_eq, uFrame _ (w6_addr_outside (off := CTRL_RET_PC * 8) (by decide) (by decide) hf.2.2.2.1), ← w6CtrlAddr_eq]
    simp only [sEnt, s8, s6, s4, s2, s1, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (heap := heap) (i := CTRL_RET_PC) (j := CTRL_MODE) (by decide) (by decide) (by decide) hf.2.2.2.1),
      getMem_setReg, getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_RET_PC) (by decide) (by decide) hf.2.2.2.1),
      getMem_setReg, getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_RET_PC) (by decide) (by decide) hf.2.2.2.1),
      getMem_setReg, getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_RET_PC) (by decide) (by decide) hf.2.2.2.1)]
    exact MachineState.getMem_setMem_eq
  have hu_extra : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
      (∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] : List Nat), off ≠ c * 8) →
      u.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := by
    intro off hoff hal hnc
    rw [uFrame _ (w6_addr_outside hoff hal hf.2.2.2.1)]
    simp only [sEnt, s8, s6, s4, s2, s1, getMem_setPC, w6CtrlAddr_eq]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne hoff (by decide : CTRL_MODE * 8 + 8 ≤ W6_EXTRA_BYTES) (hnc CTRL_MODE (by simp)) hf.2.2.2.1),
      getMem_setReg, getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hoff (by decide) hf.2.2.2.1),
      getMem_setReg, getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hoff (by decide) hf.2.2.2.1),
      getMem_setReg, getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hoff (by decide) hf.2.2.2.1),
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne hoff (by decide : CTRL_RET_PC * 8 + 8 ≤ W6_EXTRA_BYTES) (hnc CTRL_RET_PC (by simp)) hf.2.2.2.1)]
  by_cases hneg : CellOuter64.negative measured
  · have hpc_u : u.pc = pcAt 2081 := by
      have hp := uRes.pc; rw [if_pos hneg] at hp; exact hp
    have cRet := w6_hook_2081_ret hs hkp hp u hpc_u hu29 hu_mode hu_ret hret_even
    refine ⟨_, _, _, (cPre.trans uRes.execution).trans cRet, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
    · simp only [getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    · simp only [getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu29
    · simp only [getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu30
    · have hr1 : Realizes ((u.setReg .x21 0#64).setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))) heap measured :=
        realizes_of_memory uRes.realizes (by simp only [mem_setReg_eq])
      have hr2 : Realizes (((u.setReg .x21 0#64).setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setMem (w6CtrlAddr heap CTRL_LOVASZ_RES) 1#64) heap measured := by
        rw [w6CtrlAddr_eq]; exact realizes_setMem_w6Addr 1#64 hr1 (off := CTRL_LOVASZ_RES * 8) (by decide) hf.2.2.2.1
      exact realizes_of_memory hr2 (by simp only [mem_setPC, mem_setReg_eq]; rfl)
    · rw [if_pos hneg]; simp only [getMem_setPC, getMem_setReg]; exact MachineState.getMem_setMem_eq
    · intro slot hmem
      have hsl : slot < 64 ∧ slot ∈ CellBody64.slots := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, CellBody64.slots] at hmem ⊢; omega
      simp only [getMem_setPC, getMem_setReg]
      rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_LOVASZ_RES) (by decide) hsl.1 hf.2.2.2.1).symm,
        getMem_setReg, getMem_setReg]
      exact (uRes.controls slot hsl.2).trans (hsEnt_slot_kept slot hmem)
    · intro off hoff hal hnc
      simp only [getMem_setPC, getMem_setReg, w6CtrlAddr_eq]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne hoff (by decide : CTRL_LOVASZ_RES * 8 + 8 ≤ W6_EXTRA_BYTES) (hnc CTRL_LOVASZ_RES (by simp)) hf.2.2.2.1),
        getMem_setReg, getMem_setReg]
      exact hu_extra off hoff hal hnc
  · have hpc_u : u.pc = pcAt 2077 := by
      have hp := uRes.pc; rw [if_neg hneg] at hp; exact hp
    have cRet := w6_hook_2077_ret hs hkp hp u hpc_u hu29 hu_mode (by decide) hu_ret hret_even
    refine ⟨_, _, _, (cPre.trans uRes.execution).trans cRet, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
    · simp only [getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    · simp only [getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu29
    · simp only [getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu30
    · have hr1 : Realizes ((u.setReg .x21 2#64).setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))) heap measured :=
        realizes_of_memory uRes.realizes (by simp only [mem_setReg_eq])
      have hr2 : Realizes (((u.setReg .x21 2#64).setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setMem (w6CtrlAddr heap CTRL_LOVASZ_RES) 0#64) heap measured := by
        rw [w6CtrlAddr_eq]; exact realizes_setMem_w6Addr 0#64 hr1 (off := CTRL_LOVASZ_RES * 8) (by decide) hf.2.2.2.1
      exact realizes_of_memory hr2 (by simp only [mem_setPC, mem_setReg_eq]; rfl)
    · rw [if_neg hneg]; simp only [getMem_setPC, getMem_setReg]; exact MachineState.getMem_setMem_eq
    · intro slot hmem
      have hsl : slot < 64 ∧ slot ∈ CellBody64.slots := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, CellBody64.slots] at hmem ⊢; omega
      simp only [getMem_setPC, getMem_setReg]
      rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_LOVASZ_RES) (by decide) hsl.1 hf.2.2.2.1).symm,
        getMem_setReg, getMem_setReg]
      exact (uRes.controls slot hsl.2).trans (hsEnt_slot_kept slot hmem)
    · intro off hoff hal hnc
      simp only [getMem_setPC, getMem_setReg, w6CtrlAddr_eq]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne hoff (by decide : CTRL_LOVASZ_RES * 8 + 8 ≤ W6_EXTRA_BYTES) (hnc CTRL_LOVASZ_RES (by simp)) hf.2.2.2.1),
        getMem_setReg, getMem_setReg]
      exact hu_extra off hoff hal hnc

/-- Complete execution spec for `fn_call_swap(x10 = row)` (`LBL_fn_call_swap = 3654`). -/
theorem w6_call_swap_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (n row : Nat) (values : Heap) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_call_swap)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 row)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hsmall : n ≤ 1024) (hpos : 1 ≤ row) (hinside : row < n)
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hsafe : AllSafe (CellSwap64.plan n row) values) :
    ∃ t steps cycles,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t (w6Heap cfg p k a b) (CellSwap64.state values n row) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress (w6Heap cfg p k a b) slot) = s.getMem (slotAddress (w6Heap cfg p k a b) slot)) ∧
      W6ExtraPreservedExcept (w6Heap cfg p k a b) s t [CTRL_MODE, CTRL_RET_PC] ∧
      steps ≤ CapacityBudget.swapCap + 36 ∧
      cycles ≤ CapacityBudget.swapCap + 36 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hretA := w6_ctrl_addr_eq heap CTRL_RET_PC (by decide)
  have hmodA := w6_ctrl_addr_eq heap CTRL_MODE (by decide)
  have hs3A := w6_slot_addr_eq heap 3 (by decide)
  have hs10A := w6_slot_addr_eq heap 10 (by decide)
  have hs11A := w6_slot_addr_eq heap 11 (by decide)
  have hrow1 : BitVec.ofNat 64 row + signExtend12 (BitVec.ofNat 12 1) = BitVec.ofNat 64 (row + 1) := by
    rw [signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add]
  have hrowm1 : BitVec.ofNat 64 row + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (row - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hsgn : signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
    rw [hsgn, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hlt1 : row < 2 ^ 64 := by omega
    have hlt2 : row - 1 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 < 2 ^ 64), Nat.mod_eq_of_lt hlt2]
    have hrew : row + (2 ^ 64 - 1) = (row - 1) + 2 ^ 64 := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
  have c0 := w6_step_sd (regions := regs) (by decide) .x28 .x1 _ (w6_code_wrappers_at cfg 3654 13 rfl (by decide) _ rfl)
    s hpc (addr := w6CtrlAddr heap CTRL_RET_PC) (val := retPC) (by rw [hx28]; exact hretA)
    (hs.w6_rw hkp hp (off := CTRL_RET_PC * 8) (by decide) (by decide)) hx1
  let s1 := s.setMem (w6CtrlAddr heap CTRL_RET_PC) retPC
  have c1 := w6_step_sd (regions := regs) (by decide) .x29 .x10 _ (w6_code_wrappers_at cfg 3655 14 rfl (by decide) _ rfl)
    (s1.setPC (pcAt 3655)) rfl (addr := slotAddress heap 3) (val := BitVec.ofNat 64 row)
    (by rw [getReg_setPC, getReg_setMem, hx29]; exact hs3A) (hs.slot_rw hkp hp (by decide)) hx10
  let s2 := s1.setMem (slotAddress heap 3) (BitVec.ofNat 64 row)
  have c2 := w6_step_addi (regions := regs) (by decide) .x2 .x10 _ (w6_code_wrappers_at cfg 3656 15 rfl (by decide) _ rfl)
    (s2.setPC (pcAt 3656)) rfl (val := BitVec.ofNat 64 (row + 1)) (by rw [getReg_setPC, getReg_setMem, getReg_setMem, hx10]; exact hrow1)
  have c3 := w6_step_sd (regions := regs) (by decide) .x29 .x2 _ (w6_code_wrappers_at cfg 3657 16 rfl (by decide) _ rfl)
    ((s2.setReg .x2 (BitVec.ofNat 64 (row + 1))).setPC (pcAt 3657)) rfl (addr := slotAddress heap 10) (val := BitVec.ofNat 64 (row + 1))
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, getReg_setMem, hx29]; exact hs10A)
    (hs.slot_rw hkp hp (by decide)) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
  let s4 := (s2.setReg .x2 (BitVec.ofNat 64 (row + 1))).setMem (slotAddress heap 10) (BitVec.ofNat 64 (row + 1))
  have c4 := w6_step_addi (regions := regs) (by decide) .x2 .x10 _ (w6_code_wrappers_at cfg 3658 17 rfl (by decide) _ rfl)
    (s4.setPC (pcAt 3658)) rfl (val := BitVec.ofNat 64 (row - 1))
    (by rw [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, getReg_setMem, hx10]; exact hrowm1)
  have c5 := w6_step_sd (regions := regs) (by decide) .x29 .x2 _ (w6_code_wrappers_at cfg 3659 18 rfl (by decide) _ rfl)
    ((s4.setReg .x2 (BitVec.ofNat 64 (row - 1))).setPC (pcAt 3659)) rfl (addr := slotAddress heap 11) (val := BitVec.ofNat 64 (row - 1))
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, getReg_setReg_ne _ _ _ (by decide),
      getReg_setMem, getReg_setMem, hx29]; exact hs11A)
    (hs.slot_rw hkp hp (by decide)) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
  let s6 := (s4.setReg .x2 (BitVec.ofNat 64 (row - 1))).setMem (slotAddress heap 11) (BitVec.ofNat 64 (row - 1))
  have c6 := w6_step_addi (regions := regs) (by decide) .x2 .x0 _ (w6_code_wrappers_at cfg 3660 19 rfl (by decide) _ rfl)
    (s6.setPC (pcAt 3660)) rfl (val := 3#64) (by rw [getReg_x0]; decide)
  have c7 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _ (w6_code_wrappers_at cfg 3661 20 rfl (by decide) _ rfl)
    ((s6.setReg .x2 3#64).setPC (pcAt 3661)) rfl (addr := w6CtrlAddr heap CTRL_MODE) (val := 3#64)
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, getReg_setReg_ne _ _ _ (by decide),
      getReg_setMem, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, getReg_setMem, hx28]; exact hmodA)
    (hs.w6_rw hkp hp (off := CTRL_MODE * 8) (by decide) (by decide)) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
  let s8 := (s6.setReg .x2 3#64).setMem (w6CtrlAddr heap CTRL_MODE) 3#64
  have c8 := w6_step_jal_x0 (regions := regs) (target := 2081) (by decide) (BitVec.ofNat 21 2090828)
    (w6_code_wrappers_at cfg 3662 21 rfl (by decide) _ rfl) (s8.setPC (pcAt 3662)) rfl (by decide)
  let sEnt := s8.setPC (pcAt 2081)
  have cPre : Cps (w6Image cfg) regs s sEnt 9 9 := by
    have p1 := cps_chain c0 c1 (by rfl)
    have p2 := cps_chain p1 c2 (by rw [setPC_setMem_comm, setPC_overwrite])
    have p3 := cps_chain p2 c3 (by rw [setPC_setReg_comm, setPC_overwrite])
    have p4 := cps_chain p3 c4 (by rw [setPC_setMem_comm, setPC_overwrite])
    have p5 := cps_chain p4 c5 (by rw [setPC_setReg_comm, setPC_overwrite])
    have p6 := cps_chain p5 c6 (by rw [setPC_setMem_comm, setPC_overwrite])
    have p7 := cps_chain p6 c7 (by rw [setPC_setReg_comm, setPC_overwrite])
    exact cps_finish (cps_chain p7 c8 (by rw [setPC_setMem_comm, setPC_overwrite])) (by rw [setPC_overwrite]) rfl rfl
  have hsEnt_29 : sEnt.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [sEnt, s8, s6, s4, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hx29
  have hsEnt_30 : sEnt.getReg .x30 = s.getReg .x30 := by
    simp only [sEnt, s8, s6, s4, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hsEnt_mode : sEnt.getMem (w6CtrlAddr heap CTRL_MODE) = 3#64 := by
    simp only [sEnt, s8, getMem_setPC]; exact MachineState.getMem_setMem_eq
  have hsEnt_real : Realizes sEnt heap values := by
    have r1 : Realizes s1 heap values := by
      change Realizes (s.setMem (w6CtrlAddr heap CTRL_RET_PC) retPC) heap values
      rw [w6CtrlAddr_eq]; exact realizes_setMem_w6Addr retPC hreal (off := CTRL_RET_PC * 8) (by decide) hf.2.2.2.1
    have r2 := realizes_setMem_slot (BitVec.ofNat 64 row) r1 (by decide : 3 < 64) hf.2.2.2.2
    have r3 := realizes_setMem_slot (BitVec.ofNat 64 (row + 1)) (realizes_of_memory r2 (mem_setReg_eq s2 .x2 (BitVec.ofNat 64 (row + 1)))) (by decide : 10 < 64) hf.2.2.2.2
    have r4 := realizes_setMem_slot (BitVec.ofNat 64 (row - 1)) (realizes_of_memory r3 (mem_setReg_eq s4 .x2 (BitVec.ofNat 64 (row - 1)))) (by decide : 11 < 64) hf.2.2.2.2
    have r5 : Realizes s8 heap values := by
      change Realizes ((s6.setReg .x2 3#64).setMem (w6CtrlAddr heap CTRL_MODE) 3#64) heap values
      rw [w6CtrlAddr_eq]; exact realizes_setMem_w6Addr 3#64 (realizes_of_memory r4 (mem_setReg_eq s6 .x2 3#64)) (off := CTRL_MODE * 8) (by decide) hf.2.2.2.1
    exact realizes_of_memory r5 (mem_setPC _ _)
  have hsEnt_s3 : sEnt.getMem (slotAddress heap 3) = BitVec.ofNat 64 row := by
    simp only [sEnt, s8, s6, s4, s2, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_MODE) (by decide) (by decide) hf.2.2.2.1).symm, getMem_setReg,
      getMem_setMem_ne _ _ _ _ (CellControl64.slots_apart heap 3 11 hf.2.2.2.2 (by decide) (by decide) (by decide)), getMem_setReg,
      getMem_setMem_ne _ _ _ _ (CellControl64.slots_apart heap 3 10 hf.2.2.2.2 (by decide) (by decide) (by decide)), getMem_setReg]
    exact MachineState.getMem_setMem_eq
  have hsEnt_s10 : sEnt.getMem (slotAddress heap 10) = BitVec.ofNat 64 (row + 1) := by
    simp only [sEnt, s8, s6, s4, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_MODE) (by decide) (by decide) hf.2.2.2.1).symm, getMem_setReg,
      getMem_setMem_ne _ _ _ _ (CellControl64.slots_apart heap 10 11 hf.2.2.2.2 (by decide) (by decide) (by decide)), getMem_setReg]
    exact MachineState.getMem_setMem_eq
  have hsEnt_s11 : sEnt.getMem (slotAddress heap 11) = BitVec.ofNat 64 (row - 1) := by
    simp only [sEnt, s8, s6, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_MODE) (by decide) (by decide) hf.2.2.2.1).symm, getMem_setReg]
    exact MachineState.getMem_setMem_eq
  have hsEnt_slot_kept : ∀ slot ∈ ([0, 1, 2] : List Nat), sEnt.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot) := by
    intro slot hmem
    have hsl : slot < 64 ∧ slot ≠ 3 ∧ slot ≠ 10 ∧ slot ≠ 11 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    simp only [sEnt, s8, s6, s4, s2, s1, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_MODE) (by decide) hsl.1 hf.2.2.2.1).symm, getMem_setReg,
      getMem_setMem_ne _ _ _ _ (CellControl64.slots_apart heap slot 11 hf.2.2.2.2 hsl.1 (by decide) hsl.2.2.2), getMem_setReg,
      getMem_setMem_ne _ _ _ _ (CellControl64.slots_apart heap slot 10 hf.2.2.2.2 hsl.1 (by decide) hsl.2.2.1), getMem_setReg,
      getMem_setMem_ne _ _ _ _ (CellControl64.slots_apart heap slot 3 hf.2.2.2.2 hsl.1 (by decide) hsl.2.1),
      getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_RET_PC) (by decide) hsl.1 hf.2.2.2.1).symm]
  have hsEnt_s2 : sEnt.getMem (slotAddress heap 2) = BitVec.ofNat 64 n :=
    (hsEnt_slot_kept 2 (by simp)).trans hslot2
  obtain ⟨u, uS, uC, uRes, uSB, uCB, uFrame⟩ := w6_swap_at hs hkp hp n row values sEnt rfl hsEnt_29
    hsEnt_mode hsmall hpos hinside hsEnt_s3 hsEnt_s10 hsEnt_s11 hsEnt_s2 hsEnt_real hsafe
  have hu29 : u.getReg .x29 = BitVec.ofNat 64 heap := (uRes.registers .x29 (Or.inl rfl)).trans hsEnt_29
  have hu30 : u.getReg .x30 = s.getReg .x30 := (uRes.registers .x30 (Or.inr rfl)).trans hsEnt_30
  have hu_mode : u.getMem (w6CtrlAddr heap CTRL_MODE) = 3#64 := by
    rw [w6CtrlAddr_eq, uFrame _ (w6_addr_outside (off := CTRL_MODE * 8) (by decide) (by decide) hf.2.2.2.1), ← w6CtrlAddr_eq]; exact hsEnt_mode
  have hu_ret : u.getMem (w6CtrlAddr heap CTRL_RET_PC) = retPC := by
    rw [w6CtrlAddr_eq, uFrame _ (w6_addr_outside (off := CTRL_RET_PC * 8) (by decide) (by decide) hf.2.2.2.1), ← w6CtrlAddr_eq]
    simp only [sEnt, s8, s6, s4, s2, s1, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (heap := heap) (i := CTRL_RET_PC) (j := CTRL_MODE) (by decide) (by decide) (by decide) hf.2.2.2.1),
      getMem_setReg, getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_RET_PC) (by decide) (by decide) hf.2.2.2.1),
      getMem_setReg, getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_RET_PC) (by decide) (by decide) hf.2.2.2.1),
      getMem_setReg, getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_RET_PC) (by decide) (by decide) hf.2.2.2.1)]
    exact MachineState.getMem_setMem_eq
  have cRet := w6_hook_2978_ret hs hkp hp u uRes.pc hu29 hu_mode (by decide) hu_ret hret_even
  refine ⟨_, _, _, (cPre.trans uRes.execution).trans cRet, rfl, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  · simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu29
  · simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu30
  · exact realizes_of_memory uRes.realizes (by simp [MachineState.setPC, MachineState.setReg])
  · intro slot hmem
    have hsl : slot ∈ CellBody64.slots := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, CellBody64.slots] at hmem ⊢; omega
    simpa only [getMem_setPC, getMem_setReg] using (uRes.controls slot hsl).trans (hsEnt_slot_kept slot hmem)
  · intro off hoff hal hnc
    simpa only [getMem_setPC, getMem_setReg] using
      (uFrame _ (w6_addr_outside hoff hal hf.2.2.2.1)).trans (by
        simp only [sEnt, s8, s6, s4, s2, s1, getMem_setPC, w6CtrlAddr_eq]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne hoff (by decide : CTRL_MODE * 8 + 8 ≤ W6_EXTRA_BYTES) (hnc CTRL_MODE (by simp)) hf.2.2.2.1),
          getMem_setReg, getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hoff (by decide) hf.2.2.2.1),
          getMem_setReg, getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hoff (by decide) hf.2.2.2.1),
          getMem_setReg, getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hoff (by decide) hf.2.2.2.1),
          getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne hoff (by decide : CTRL_RET_PC * 8 + 8 ≤ W6_EXTRA_BYTES) (hnc CTRL_RET_PC (by simp)) hf.2.2.2.1)])

/-! ## Section 4: `w6_startup_to_entry_at` (`0 → LBL_w6_entry`) and `w6_exit_output_at` (`2990 → .success`) -/

/-- Execute the entire startup + input + initializer + initial HexLLL + entry hook
(`0 → LBL_w6_entry`) on `w6Image cfg`, producing a fully LLL-reduced basis with
`TargetBounds.Boundary`, `CellLovasz64.Constants`, and ALL W6 extra memory still zero! -/
theorem w6_startup_to_entry_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hoff0 : cfg.heapOff = 0) (basis : Basis k)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hinput : RiscvDimensionInput p basis) :
    ∃ (t : State) (steps cycles : Nat) (values : Heap) (nativeState : Core.State k k),
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b))
        (riscvDimensionInitial p (w6Image cfg) basis S a b) t steps cycles ∧
      t.pc = pcAt LBL_w6_entry ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = BitVec.ofNat 64 k ∧
      t.getMem (slotAddress (w6Heap cfg p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      t.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 k ∧
      Realizes t (w6Heap cfg p k a b) values ∧
      Controller64.NativeView (project values) nativeState ∧
      TargetBounds.Boundary nativeState ∧
      Hex.isLLLReduced nativeState.b (99 / 100) (1 / 2) ∧
      (∀ v, Hex.Matrix.memLattice nativeState.b v ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis basis) v) ∧
      Hex.GramSchmidt.Int.gramDet nativeState.b k le_rfl =
        Hex.GramSchmidt.Int.gramDet (LLLInputBasis.fromBasis basis) k le_rfl ∧
      CellLovasz64.Constants values ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 → t.getMem (w6Addr (w6Heap cfg p k a b) off) = 0#64) ∧
      steps ≤ 12 * CellRiscv64.coreBudget + 9 ∧
      cycles ≤ 12 * CellRiscv64.coreBudget + 9 := by
  let s0 := riscvDimensionInitial p (w6Image cfg) basis S a b
  let heap := w6Heap cfg p k a b
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  have hf := hs.layout_facts hkp hp
  -- 1. Startup + Input (`0 → 337`)
  have hdata := hs.input_data hoff0 basis hk1 hkp hp
  have hload := CellStartup64.input_at hdata
  obtain ⟨cLoad, hLoadFrame⟩ := w6_transport_startup_input hs hkp hp hload.execution hload.pc
  -- 2. Initializer (`337 → 988`)
  have hbounded := TargetBounds.fromBasis_entries hp1024 basis hinput
  have hindep := LLLInputBasis.fromBasis_independent basis hinput.1
  have hstored := w6_loaded_stores hs basis hkp hp hinput
  let vLoad := CellStartup64.loadedValues s0 DIMENSION_INPUT_BASE k (inputLimbs p)
  let sLoad := CellStartup64.inputState k (inputLimbs p) s0
  obtain ⟨⟨sInit, initS, initC, initRes⟩, initView⟩ := CellInitExecution64.initializer_native_at
    (some (w6TightRegs cfg p k a b)) sLoad heap hk1024 hload.pc hload.global hload.size vLoad
    hload.realizes hdata.space hdata.access (LLLInputBasis.fromBasis basis) hbounded hindep hstored
  obtain ⟨cInit, hInitFrame⟩ := w6_transport_init hs hkp hp initRes.execution initRes.pc
  -- 3. Initial HexLLL (`988 → 2989`)
  let vInit := executeCalls ((Initializer64.plan k).map liftCall) vLoad
  have hconst : CellLovasz64.Constants vInit :=
    ⟨by dsimp only [vInit]; rw [CellOuter64.initializer_constant]
        exact CellStartup64.loaded_constants s0 DIMENSION_INPUT_BASE k (inputLimbs p) ⟨3, by decide⟩,
     by dsimp only [vInit]; rw [CellOuter64.initializer_fifty]
        exact CellStartup64.loaded_constants s0 DIMENSION_INPUT_BASE k (inputLimbs p) ⟨2, by decide⟩⟩
  have hInit29 := (initRes.persistent.registers .x29 (Or.inl rfl)).trans hload.global
  have hInit30 := (initRes.persistent.registers .x30 (Or.inr rfl)).trans hload.dimension
  have hInitS2 := (initRes.persistent.controls 2 (by decide) (by decide)).trans hload.size
  have hInitMode : sInit.getMem (w6CtrlAddr heap CTRL_MODE) = 0#64 := by
    have hout := w6_addr_outside (off := CTRL_MODE * 8) (by decide) (by decide) hf.2.2.2.1
    rw [w6CtrlAddr_eq, hInitFrame _ hout, hLoadFrame _ hout]
    exact w6_initial_extra_zero hs basis hkp hp (off := CTRL_MODE * 8) (by decide)
  obtain ⟨sOut, outS, outC, outRes⟩ := CellOuter64.native_run_at (LLLInputBasis.fromBasis basis)
    (some (w6TightRegs cfg p k a b)) sInit heap vInit hk1 hk1024 hbounded hindep initView hconst
    initRes.pc hInit29 hInit30 hInitS2 initRes.realizes hdata.space hdata.access
  obtain ⟨outS', outC', cHex, hHexS, hHexC, hHexFrame⟩ :=
    w6_transport_hexlll hs hkp hp initRes.pc hInit29 hInitMode outRes.execution outRes.pc
  -- 4. Hook `2989 → LBL_w6_entry`
  have hOutPhase : sOut.getMem (w6CtrlAddr heap CTRL_PHASE) = 0#64 := by
    have hout := w6_addr_outside (off := CTRL_PHASE * 8) (by decide) (by decide) hf.2.2.2.1
    rw [w6CtrlAddr_eq, hHexFrame _ hout, hInitFrame _ hout, hLoadFrame _ hout]
    exact w6_initial_extra_zero hs basis hkp hp (off := CTRL_PHASE * 8) (by decide)
  have cEnt := w6_hook_2989_entry hs hkp hp sOut outRes.pc outRes.global hOutPhase
  -- Unpack native invariant at `k`
  obtain ⟨passes, swaps, nativeState, counted, view, constFinal⟩ := outRes.invariant
  have hbdry := TargetBounds.reachable_boundary hk1024 hk1024 hbounded hindep counted.reachable
  have hlll := CellOuter64.native_reduced (LLLInputBasis.fromBasis basis) nativeState passes swaps hk1024 hbounded hindep counted
  have hlat := CellOuter64.native_lattice counted
  have hdet := CellOuter64.native_fullDet hk1024 hbounded hindep counted
  have hsb := CellRiscv64.startup_bounds k (inputLimbs p) (CellAbi64.widths p hp1024).2.1 hk1024
  have hib := CapacityBudget.init_bounds k hk1024
  refine ⟨_, _, _, _, nativeState, ((cLoad.trans cInit).trans cHex).trans cEnt, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    view, hbdry, hlll, hlat, hdet, constFinal, ?_, ?_, ?_⟩
  · simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  · simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact outRes.global
  · simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact outRes.dimension
  · simpa only [getMem_setPC, getMem_setReg] using
      (outRes.controls 1 (by simp)).trans ((initRes.persistent.controls 1 (by decide) (by decide)).trans
        (hload.destination.trans (by
          simp only [s0, riscvDimensionInitial, MachineState.getReg, MachineState.setReg]; rfl)))
  · simpa only [getMem_setPC, getMem_setReg] using (outRes.controls 2 (by simp)).trans hInitS2
  · exact realizes_of_memory outRes.realizes (by simp [MachineState.setPC, MachineState.setReg])
  · intro off hoff hal
    have hout := w6_addr_outside hoff hal hf.2.2.2.1
    simpa only [getMem_setPC, getMem_setReg] using
      (hHexFrame _ hout).trans ((hInitFrame _ hout).trans ((hLoadFrame _ hout).trans
        (w6_initial_extra_zero hs basis hkp hp hoff)))
  · have h1 := initRes.steps_bound.trans hib.1
    have h2 := outRes.steps_bound
    unfold CellRiscv64.coreBudget; omega
  · have h1 := initRes.cycles_bound.trans hib.2
    have h2 := outRes.cycles_bound
    unfold CellRiscv64.coreBudget; omega

/-- Execute `Output` (`2990 → .success`) on `w6Image cfg` and decode row 0 as the output vector! -/
theorem w6_exit_output_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hoff0 : cfg.heapOff = 0) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (values : Heap)
    (hpc : s.pc = pcAt 2990) (hx21 : s.getReg .x21 = 0)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 k)
    (hdest : s.getMem (slotAddress (w6Heap cfg p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k))
    (hdim : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 k)
    (hreal : Realizes s (w6Heap cfg p k a b) values) :
    ∃ last steps cycles,
      steps ≤ k * (41 + 16 * outputLimbs p a b) + 9 ∧
      cycles ≤ k * (46 + 16 * outputLimbs p a b) + 9 ∧
      (∀ extra, execute (w6Image cfg) (steps + extra) s (some (w6ExtRegs cfg p k S a b)) =
        { exit := .success, state := last, cycles := cycles }) ∧
      (∀ j : Fin k, ∀ l : Fin (outputLimbs p a b),
        last.getMem (CellIo64.outputAddress (riscvDimensionOutputBase p k) (j.val * outputLimbs p a b + l.val)) =
          signedLimb (values (CellStaging64.basis 0 j.val)) l.val) := by
  have hdata := hs.output_data hoff0 hkp hp (s.setPC (pcAt 2989)) hx29 hx30 hdest hdim
  have hreal' : Realizes (s.setPC (pcAt 2989)) (w6Heap cfg p k a b) values := realizes_of_memory hreal (mem_setPC _ _)
  obtain ⟨last, steps, cycles, hrun, hread, hsteps, hcycles⟩ := CellOuter64.output_success_at hdata values hreal' rfl
  obtain ⟨hs1, hc1, hrunW6⟩ := w6_transport_output hs hkp hp hpc hx21 hrun
  exact ⟨last, steps - 1, cycles - 1, by omega, by omega, hrunW6, hread⟩

#print axioms w6_phase_dec_at
#print axioms w6_swap_at
#print axioms w6_call_init_at
#print axioms w6_call_reduce_test_at
#print axioms w6_call_swap_at
#print axioms w6_startup_to_entry_at
#print axioms w6_exit_output_at

end HermiteSVP.W6.ExecCell
