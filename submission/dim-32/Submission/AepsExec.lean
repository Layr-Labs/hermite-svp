import Submission.AepsExecCore
import Submission.BlockLLL
import Submission.PrimalBlockEnum
import Submission.EuclidAsm
import Submission.AepsOpClosure

/-!
# Verified `aeps_exec` Dispatcher (`2719..2789`) & Top-Level `run_dim33` (`0..72`)

Wires `AepsExecCore`, `BlockLLL`, `PrimalBlockEnum`, `EuclidAsm`, and `AepsOpClosure` into
`aeps_op_lll`, `aeps_call_bareiss`, `aeps_op_primal_step`, `aeps_small_path`, `run_aeps_exec*`,
and `run_dim33*`.
-/

set_option autoImplicit false

namespace HermiteSVP.Gen

open scoped BigOperators Matrix
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.AepsBounds HermiteSVP.AepsScheduleBounds HermiteSVP.AepsOpClosure
open HermiteSVP.ScheduleSoundness HermiteSVP.Dim33Schedules
open HermiteSVP.EuclidAsm HermiteSVP.DualBareiss
open HermiteSVP.DualBlockNorm HermiteSVP.EuclidInsert HermiteSVP.EuclidBridge HermiteSVP.Compose

private theorem not_euclidMod_of_hdr_off {bBase k euBuf sb off : Nat}
    (hb_hdr : bBase + 8 * (k * k) ≤ sb ∨ sb + 512 ≤ bBase)
    (heu_hdr : euBuf + 8 * k ≤ sb ∨ sb + 512 ≤ euBuf)
    (hoff : off = 264 ∨ off = 272 ∨ off = 280 ∨ off = 288 ∨ off = 296 ∨ off = 368) :
    ¬EuclidMod bBase k euBuf sb (sb + off) := by
  have hmul : bBase + 8 * k * k = bBase + 8 * (k * k) := by ring
  unfold EuclidMod
  rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hb_hdr with h1|h1 <;> rcases heu_hdr with h2|h2 <;> omega

/-- Symbolic cycle cost for a single `AepsOp`. -/
def cAepsOp (k L : Nat) : AepsOp → Nat
  | .lll _ _ => 24 + cBlockLLL k L
  | .primalSvp a c =>
      32 + cBlllBareiss k L + (cPrimalBlockEnum (c - a) L + 16) +
        cPrimalEuclid k (c - a) + cBlllBareiss k L + cSrRow k L
  | .dualSvp _ _ => 0

/-- Total cycle cost for executing a schedule opcode list `ops`. -/
def cAepsOps (k L : Nat) : List AepsOp → Nat
  | [] => 2
  | op :: rest => cAepsOp k L op + cAepsOps k L rest

/-- Total cycle cost for the small-dimension path (`2 ≤ k ≤ 28`). -/
def cAepsSmall (k L : Nat) : Nat :=
  32 + cBlockLLL k L + cBlllBareiss k L +
    (cPrimalBlockEnum (min k 16) L + 16) +
    cPrimalEuclid k (min k 16)

/-- Total cycle cost for `aeps_exec` (`2719..2789`). -/
def cAepsExec (k L : Nat) : Nat :=
  if k < 29 then 32 + cAepsSmall k L else 32 + cAepsOps k L (schedOps k)

/-- Exact contract for a single `aeps_exec` schedule step (`type ∈ {0, 1, 2}`):
dispatches `block_lll`, `primalSvp`, or `dualSvp`, preserving `AepsInv` and advancing
the `ScheduleSoundness.ExecOps` semantics. -/
def AepsStepContract {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase) : Prop :=
  ∀ (s : State) (op : AepsOp) (ptr rem : Nat),
    s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) →
    AepsInv ctx s →
    rdW s (sb + 288) = BitVec.ofNat 64 ptr →
    rdW s (sb + 296) = BitVec.ofNat 64 (rem + 1) →
    rem + 1 < 2 ^ 64 →
    (ptr + 8 ≤ MEMORY_BYTES ∧ ptr % 8 = 0 ∧ regions.permits image ptr 8 false = true) →
    (∃ w : Nat, w < 2 ^ 24 ∧ rdW s ptr = BitVec.ofNat 64 w ∧ decodeOp w = op ∧
      (w / 256) % 256 = (match op with | .lll a _ => a | .primalSvp a _ => a | .dualSvp a _ => a) ∧
      w % 256 = (match op with | .lll _ c => c | .primalSvp _ c => c | .dualSvp _ c => c)) →
    (match op with | .lll a c => a < c ∧ c ≤ k | .primalSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16 | .dualSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16) →
    ∃ sf : State,
      GuardedRunsLe regions s sf (cAepsOp k L op) (cAepsOp k L op) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
      AepsInv ctx sf ∧
      rdW sf (sb + 288) = BitVec.ofNat 64 (ptr + 8) ∧
      rdW sf (sb + 296) = BitVec.ofNat 64 rem ∧
      OpSpec k hermiteR op (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ

/-- Induction over `ops` executing the `aeps_lp` loop (`2756..2787 → 2788`). -/
theorem aeps_sched_loop {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hstep : AepsStepContract ctx) :
    ∀ (ops : List AepsOp) (ptr : Nat) (s : State),
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) →
      AepsInv ctx s →
      rdW s (sb + 288) = BitVec.ofNat 64 ptr →
      rdW s (sb + 296) = BitVec.ofNat 64 ops.length →
      ops.length < 2 ^ 64 →
      (∀ i (hi : i < ops.length),
        ((ptr + 8 * i) + 8 ≤ MEMORY_BYTES ∧ (ptr + 8 * i) % 8 = 0 ∧
          regions.permits image (ptr + 8 * i) 8 false = true) ∧
        ¬AepsMod bBase mBase nBase eBase euBuf k L sb tb (ptr + 8 * i) ∧
        ∃ w : Nat, w < 2 ^ 24 ∧ rdW s (ptr + 8 * i) = BitVec.ofNat 64 w ∧ decodeOp w = ops[i] ∧
          (w / 256) % 256 = (match ops[i] with | .lll a _ => a | .primalSvp a _ => a | .dualSvp a _ => a) ∧
          w % 256 = (match ops[i] with | .lll _ c => c | .primalSvp _ c => c | .dualSvp _ c => c)) →
      (∀ op ∈ ops, match op with
        | .lll a c => a < c ∧ c ≤ k
        | .primalSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16
        | .dualSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (cAepsOps k L ops) (cAepsOps k L ops) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_ret) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
        AepsInv ctx sf ∧
        ExecOps k hermiteR ops (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ := by
  have hh_lt := ctx.hhdr.lt_pow64
  have h296r := ctx.hhdr.slot (off := 37) (by decide)
  intro ops
  induction ops with
  | nil =>
    intro ptr s hpc hinv _ hrem _ _ _
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 2756) (addr := sb + 296) (by omega) hpc dec_2756
      (by rw [hinv.2.2.2.2.1, show (296 : BitVec 12) = BitVec.ofNat 12 296 from rfl, bv64_add_sext12_nat (off := 296) (by decide)]) h296r.1 h296r.2.1 h296r.2.2.2 (by decide)
    obtain ⟨sf, r2, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := s1) (idx := 2757) (target := 2788) (by omega) hpc1 dec_2757 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, show rdW s _ = 0#64 from hrem, getReg_x0]; simp only [beq_self_eq_true, ite_true, hpc1]
          rw [show (124 : BitVec 13) = BitVec.ofNat 13 124 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 2757) (target := 2788) (off := 124) (by decide) (by decide)))
    have hm_all : sf.mem = s.mem := hmf.trans hm1
    have hcs : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r := fun r hr h1 =>
      (hrf r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    refine ⟨sf, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by simp [cAepsOps]) (by simp [cAepsOps]),
      hpcf, hcs, MemExcept.of_mem_eq hm_all _,
      ⟨(hcs .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1,
       (hcs .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1,
       (hcs .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1,
       (hcs .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1,
       (hcs .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1,
       (hcs .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1,
       (hcs .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1,
       (hcs .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1,
       (hcs .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1,
       (hcs .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1,
       (hcs .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
       by simp [rdW, MachineState.getMem, hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.1,
       by simp [rdW, MachineState.getMem, hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [getS_of_mem_eq hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [getS_of_mem_eq hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [getS_of_mem_eq hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       fun off ho => by simp [rdW, MachineState.getMem, hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho,
       by rw [readB_of_mem_eq hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [readB_of_mem_eq hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [readB_of_mem_eq hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
      by
        rw [readB_of_mem_eq hm_all]
        exact ExecOps.nil _⟩
  | cons op rest ih =>
    intro ptr s hpc hinv hptr hrem hlen_lt hwords hwf
    obtain ⟨hpok0, _, hw0⟩ := hwords 0 (by simp)
    obtain ⟨s1, r1, hpc1, hreg1, hmem1, hinv1, h288_1, h296_1, hop_spec⟩ :=
      hstep s op ptr rest.length hpc hinv hptr
        (by simpa using hrem)
        (by simp at hlen_lt; omega)
        (by simpa using hpok0)
        (by simpa using hw0)
        (hwf op (by simp))
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hinvf, hrest_spec⟩ :=
      ih (ptr + 8) s1 hpc1 hinv1 h288_1 h296_1 (by simp at hlen_lt; omega)
        (fun i hi => by
          obtain ⟨hpoki, hnotmod, wi, hwlt, hwi, hdi, hae, hce⟩ := hwords (i + 1) (by simp; omega)
          have heq : ptr + 8 + 8 * i = ptr + 8 * (i + 1) := by ring
          refine ⟨by rwa [heq], by rwa [heq], wi, hwlt, ?_, hdi, hae, hce⟩
          rw [heq, hmem1 _ (by have := hpoki.1; unfold MEMORY_BYTES at this; omega) hnotmod]
          exact hwi)
        (fun op' hm => hwf op' (by simp [hm]))
    exact ⟨sf, (r1.thenDo rf).mono (by simp [cAepsOps]) (by simp [cAepsOps]),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hreg1 r hr h1),
      hmem1.trans hmemf, hinvf, ExecOps.cons hop_spec hrest_spec⟩

/-- Top-level `aeps_exec` (`2719..2789`):
- For `2 ≤ k ≤ 28`, runs the small-dimension path (`block_lll(0, k)` → `bareiss_gs` →
  `primal_block_enum(0, min k 16)` → `primal_euclid_insert(0, min k 16)`), yielding
  `Dim33Schedules.gamma_treeSmall_le_459`.
- For `29 ≤ k ≤ 33`, reads `schedHdr k` and executes `schedOps k` from `Submission.Data`,
  yielding `Dim33Schedules.gamma_dim33_le_459`. -/
theorem run_aeps_exec {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase ret : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hstep : AepsStepContract ctx) {s : State}
    (hsmall : ∀ s1 : State,
      k < 29 →
      s1.pc = BitVec.ofNat 64 (4096 + 4 * 2730) →
      AepsInv ctx s1 →
      rdW s1 (sb + 256) = BitVec.ofNat 64 (4096 + 4 * ret) →
      readB s1 bBase k = readB s bBase k →
      ∃ sf : State,
        GuardedRunsLe regions s1 sf (cAepsSmall k L) (cAepsSmall k L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_ret) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s1.getReg r) ∧
        MemExcept s1 sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
        AepsInv ctx sf ∧
        rdW sf (sb + 256) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        ExecOps k hermiteR (compile false 0 k (treeSmall k)) (Matrix.of (readB s1 bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_exec))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 eBase)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx25 : s.getReg .x25 = 99#64)
    (hx26 : s.getReg .x26 = 100#64)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (hzero : getS s (tb + 28 * (8 * L)) L = 0)
    (hzero2 : getS s (tb + 28 * (8 * L)) (2 * L) = 0)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hdata : ∀ off, off + 7 < dataLen → rdW s (dataBase + off) = image.dataWord off)
    (hdet0 : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hgs0 : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 59)
    (hbd0 : BlllBdBounds (readB s bBase k))
    (hrows0 : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 108) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cAepsExec k L) (cAepsExec k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => AepsMod bBase mBase nBase eBase euBuf k L sb tb a ∨ a = sb + 256) ∧
      (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
      (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ (2 : ℚ) ^ 108) ∧
      ExecOps k hermiteR (if k < 29 then compile false 0 k (treeSmall k) else schedOps k)
        (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ := by
  have hk2 := ctx.hk2; have hk33 := ctx.hk33
  have hh_lt := ctx.hhdr.lt_pow64
  -- 1. Prologue (2719..2729 → 2730)
  obtain ⟨s1, r1, hpc1, hreg1, hmem1, h256_1, h280_1, h368_1⟩ :=
    aeps_prologue ctx hpc hra hx8 hx18 hx21 hx24
  have hcs1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr h1 =>
    hreg1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)
  have hB1 : readB s1 bBase k = readB s bBase k := by
    funext r c
    have hdisj := ctx.hb_hdr
    have hle := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt
    change (rdW s1 _).toInt = (rdW s _).toInt
    rw [hmem1 _ (by have := ctx.hb.lt_pow64; omega) (by rcases hdisj with h|h <;> omega)]
  have hinv1 : AepsInv ctx s1 :=
    ⟨(hcs1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8,
     (hcs1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9,
     (hcs1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18,
     (hcs1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19,
     (hcs1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21,
     (hcs1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22,
     (hcs1 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23,
     (hcs1 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24,
     (hcs1 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25,
     (hcs1 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26,
     (hcs1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27,
     h280_1, h368_1,
     (getS_congr fun l hl => hmem1 _ (by have := ctx.htb.lt_pow64; have := ctx.hL30; omega)
       (by have := ctx.hL30; rcases ctx.htb_hdr with h|h <;> omega)).trans hzero,
     (getS_congr fun l hl => hmem1 _ (by have := ctx.htb.lt_pow64; have := ctx.hL30; omega)
       (by have := ctx.hL30; rcases ctx.htb_hdr with h|h <;> omega)).trans hzero2,
     (getS_congr fun l hl => hmem1 _ (by have := ctx.htb.lt_pow64; have := ctx.hL30; omega)
       (by have := ctx.hL30; rcases ctx.htb_hdr with h|h <;> omega)).trans htone,
     fun off ho => (hmem1 _ (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega)
       (by have := ctx.hdata_disj (sb + 368) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))); omega)).trans (hdata off ho),
     hB1 ▸ hdet0, hB1 ▸ hgs0, ⟨hB1 ▸ hbd0, hB1 ▸ hrows0⟩⟩
  have hmem1_mod : MemExcept s s1 (fun a => AepsMod bBase mBase nBase eBase euBuf k L sb tb a ∨ a = sb + 256) :=
    hmem1.mono fun a ha => by
      rcases ha with rfl|rfl|rfl
      · exact Or.inr rfl
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))))))
  by_cases hlt29 : k < 29
  · -- Small-dimension path (2 ≤ k ≤ 28)
    obtain ⟨s2, r2, hpc2, hreg2, hmem2, hinv2, h256_2, hexec2⟩ := hsmall s1 hlt29 hpc1 hinv1 h256_1 hB1
    obtain ⟨sf, r3, hpcf, hmf, hreg3⟩ := aeps_ret ctx.hhdr hret hpc2 hinv2.2.2.2.2.1 h256_2
    have hm_sf : sf.mem = s2.mem := hmf
    have hB_sf : readB sf bBase k = readB s2 bBase k := readB_of_mem_eq hm_sf
    refine ⟨sf, ((r1.thenDo r2).thenDo r3).mono (by simp [cAepsExec, hlt29]; omega) (by simp [cAepsExec, hlt29]; omega),
      hpcf,
      fun r hr h1 => (hreg3 r h1).trans ((hreg2 r hr h1).trans (hcs1 r hr h1)),
      hmem1_mod.trans ((hmem2.mono fun _ h => Or.inl h).trans (MemExcept.of_mem_eq hm_sf _)),
      by rw [hB_sf]; exact hinv2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hB_sf]; exact hinv2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      by rw [ite_eq_left hlt29, hB_sf, ← hB1]; exact hexec2⟩
  · -- Full DP-tree schedule path (29 ≤ k ≤ 33)
    have hk29 : 29 ≤ k := by omega
    have hge29_bv : (BitVec.ofNat 64 k).slt (signExtend12 (29 : BitVec 12)) = false := by
      rw [show signExtend12 (29 : BitVec 12) = BitVec.ofNat 64 29 by decide, bv64_slt_of_lt (by omega) (by omega)]
      exact decide_eq_false (by omega)
    obtain ⟨t1, rt1, hpct1, hmt1, hx5_t1, hrt1⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 2730) (rd := .x5) (val := 0#64) (by omega) hpc1 dec_2730 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hinv1.1, hge29_bv]; rfl) (by decide)
    obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ := step_br_ex (regions := regions) (s := t1) (idx := 2731) (target := lbl_aeps_table) (by omega) hpct1 dec_2731 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_t1, getReg_x0]; simp only [beq_self_eq_true, ite_true, hpct1]
          rw [show (56 : BitVec 13) = BitVec.ofNat 13 56 from rfl]
          exact congrArg t1.setPC (pc_branch_fwd (idx := 2731) (target := lbl_aeps_table) (off := 56) (by decide) (by decide)))
    have hmt2_s1 : t2.mem = s1.mem := hmt2.trans hmt1
    have hinv_t2 : AepsInv ctx t2 :=
      ⟨(hrt2 .x8).trans ((hrt1 .x8 (by decide)).trans hinv1.1),
       (hrt2 .x9).trans ((hrt1 .x9 (by decide)).trans hinv1.2.1),
       (hrt2 .x18).trans ((hrt1 .x18 (by decide)).trans hinv1.2.2.1),
       (hrt2 .x19).trans ((hrt1 .x19 (by decide)).trans hinv1.2.2.2.1),
       (hrt2 .x21).trans ((hrt1 .x21 (by decide)).trans hinv1.2.2.2.2.1),
       (hrt2 .x22).trans ((hrt1 .x22 (by decide)).trans hinv1.2.2.2.2.2.1),
       (hrt2 .x23).trans ((hrt1 .x23 (by decide)).trans hinv1.2.2.2.2.2.2.1),
       (hrt2 .x24).trans ((hrt1 .x24 (by decide)).trans hinv1.2.2.2.2.2.2.2.1),
       (hrt2 .x25).trans ((hrt1 .x25 (by decide)).trans hinv1.2.2.2.2.2.2.2.2.1),
       (hrt2 .x26).trans ((hrt1 .x26 (by decide)).trans hinv1.2.2.2.2.2.2.2.2.2.1),
       (hrt2 .x27).trans ((hrt1 .x27 (by decide)).trans hinv1.2.2.2.2.2.2.2.2.2.2.1),
       by simp [rdW, MachineState.getMem, hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.1,
       by simp [rdW, MachineState.getMem, hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [getS_of_mem_eq hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [getS_of_mem_eq hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [getS_of_mem_eq hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       fun off ho => by simp [rdW, MachineState.getMem, hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho,
       by rw [readB_of_mem_eq hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [readB_of_mem_eq hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [readB_of_mem_eq hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    obtain ⟨t3, rt3, hpct3, hregt3, hmemt3, h288_3, h296_3⟩ := aeps_sched_init ctx hk29 hpct2 hinv_t2
    have hinv_t3 : AepsInv ctx t3 :=
      ⟨(hregt3 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.1,
       (hregt3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.1,
       (hregt3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.1,
       (hregt3 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.1,
       (hregt3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.1,
       (hregt3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.2.1,
       (hregt3 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.2.2.1,
       (hregt3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.2.2.2.1,
       (hregt3 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.2.2.2.2.1,
       (hregt3 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.2.2.2.2.2.1,
       (hregt3 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.2.2.2.2.2.2.1,
       (hmemt3 _ (by omega) (by omega)).trans hinv_t2.2.2.2.2.2.2.2.2.2.2.2.1,
       (hmemt3 _ (by omega) (by omega)).trans hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (getS_congr fun l hl => hmemt3 _ (by have := ctx.htb.lt_pow64; have := ctx.hL30; omega)
         (by have := ctx.hL30; rcases ctx.htb_hdr with h|h <;> omega)).trans hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (getS_congr fun l hl => hmemt3 _ (by have := ctx.htb.lt_pow64; have := ctx.hL30; omega)
         (by have := ctx.hL30; rcases ctx.htb_hdr with h|h <;> omega)).trans hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (getS_congr fun l hl => hmemt3 _ (by have := ctx.htb.lt_pow64; have := ctx.hL30; omega)
         (by have := ctx.hL30; rcases ctx.htb_hdr with h|h <;> omega)).trans hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       fun off ho => (hmemt3 _ (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega)
         (by have := ctx.hdata_disj (sb + 288) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))); have := ctx.hdata_disj (sb + 296) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))); omega)).trans (hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho),
       by have hBt : readB t3 bBase k = readB t2 bBase k := by
            funext r c; have hle := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt
            change (rdW t3 _).toInt = (rdW t2 _).toInt
            rw [hmemt3 _ (by have := ctx.hb.lt_pow64; omega) (by rcases ctx.hb_hdr with h|h <;> omega)]
          rw [hBt]; exact hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by have hBt : readB t3 bBase k = readB t2 bBase k := by
            funext r c; have hle := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt
            change (rdW t3 _).toInt = (rdW t2 _).toInt
            rw [hmemt3 _ (by have := ctx.hb.lt_pow64; omega) (by rcases ctx.hb_hdr with h|h <;> omega)]
          rw [hBt]; exact hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by have hBt : readB t3 bBase k = readB t2 bBase k := by
            funext r c; have hle := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt
            change (rdW t3 _).toInt = (rdW t2 _).toInt
            rw [hmemt3 _ (by have := ctx.hb.lt_pow64; omega) (by rcases ctx.hb_hdr with h|h <;> omega)]
          rw [hBt]; exact hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hlen_eq : (schedOps k).length = (schedHdr k).2 := schedOps_len_eq k hk29 hk33
    have hwf_ops := schedOps_wf k hk29 hk33
    have hwords_t3 : ∀ i (hi : i < (schedOps k).length),
        ((dataBase + 8 * (schedHdr k).1 + 8 * i) + 8 ≤ MEMORY_BYTES ∧
          (dataBase + 8 * (schedHdr k).1 + 8 * i) % 8 = 0 ∧
          regions.permits image (dataBase + 8 * (schedHdr k).1 + 8 * i) 8 false = true) ∧
        ¬AepsMod bBase mBase nBase eBase euBuf k L sb tb (dataBase + 8 * (schedHdr k).1 + 8 * i) ∧
        ∃ w : Nat, w < 2 ^ 24 ∧ rdW t3 (dataBase + 8 * (schedHdr k).1 + 8 * i) = BitVec.ofNat 64 w ∧
          decodeOp w = (schedOps k)[i] ∧
          (w / 256) % 256 = (match (schedOps k)[i] with | .lll a _ => a | .primalSvp a _ => a | .dualSvp a _ => a) ∧
          w % 256 = (match (schedOps k)[i] with | .lll _ c => c | .primalSvp _ c => c | .dualSvp _ c => c) := by
      intro i hi
      have hmap := data_ops_eq_sched k hk29 hk33
      have hi2 : i < (schedHdr k).2 := by rwa [← hlen_eq]
      have h_off : 8 * ((schedHdr k).1 + i) + 7 < dataLen := schedHdr_off_lt k hk29 hk33 i hi2
      have heq : dataBase + 8 * (schedHdr k).1 + 8 * i = dataBase + 8 * ((schedHdr k).1 + i) := by ring
      have hwd_ok := ctx.hdata_ok.word (show (schedHdr k).1 + i < dataLen / 8 by unfold dataLen at h_off ⊢; omega)
      have hdec : decodeOp (image.dataWord (8 * ((schedHdr k).1 + i))).toNat = (schedOps k)[i] := by
        have hget := congrArg (fun l => l[i]?) hmap
        simp [hi2, hi] at hget
        exact hget
      refine ⟨by rwa [heq],
        fun hmod => by have := ctx.hdata_disj _ hmod; omega,
        (image.dataWord (8 * ((schedHdr k).1 + i))).toNat,
        data_ops_lt_pow24 k hk29 hk33 i (List.mem_range.mpr hi2),
        by rw [heq, hinv_t3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ h_off, BitVec.ofNat_toNat]; simp,
        hdec,
        by rw [← hdec]; exact decodeOp_a _,
        by rw [← hdec]; exact decodeOp_c _⟩
    obtain ⟨t4, rt4, hpct4, hregt4, hmemt4, hinvt4, hexec_t4⟩ :=
      aeps_sched_loop ctx hstep (schedOps k) (dataBase + 8 * (schedHdr k).1) t3 hpct3 hinv_t3 h288_3 (by rwa [hlen_eq])
        (by have := (schedHdr_bounds k hk29 hk33).2; omega) hwords_t3 hwf_ops
    have h256_t4 : rdW t4 (sb + 256) = BitVec.ofNat 64 (4096 + 4 * ret) := by
      rw [hmemt4 (sb + 256) (by omega) (by
            rintro (h|h|h|h|h|h|h) <;> first
              | (rcases ctx.hb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.hm_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.hn_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.he_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.heu_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (simp only [InRange] at h; omega)),
          hmemt3 (sb + 256) (by omega) (by omega),
          show rdW t2 (sb + 256) = rdW s1 (sb + 256) by simp [rdW, MachineState.getMem, hmt2_s1], h256_1]
    obtain ⟨sf, rret, hpcf, hmf, hregf⟩ := aeps_ret ctx.hhdr hret hpct4 hinvt4.2.2.2.2.1 h256_t4
    have hBt3_s : readB t3 bBase k = readB s bBase k := by
      funext r c; have hle := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt
      change (rdW t3 _).toInt = (rdW s _).toInt
      rw [hmemt3 _ (by have := ctx.hb.lt_pow64; omega) (by rcases ctx.hb_hdr with h|h <;> omega)]
      simp [rdW, MachineState.getMem, hmt2_s1]
      exact congrFun (congrFun hB1 r) c
    have hBsf_t4 : readB sf bBase k = readB t4 bBase k := readB_of_mem_eq hmf
    have r_all := ((((r1.thenDo (GuardedRunsLe.of_exact (rt1.thenDo rt2))).thenDo rt3).thenDo rt4).thenDo rret)
    exact ⟨sf, r_all.mono (by simp [cAepsExec, hlt29]; omega) (by simp [cAepsExec, hlt29, instructionCycles]; omega),
      hpcf,
      fun r hr h1 => (hregf r h1).trans ((hregt4 r hr h1).trans ((hregt3 r hr h1).trans
        ((hrt2 r).trans ((hrt1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hcs1 r hr h1))))),
      hmem1_mod.trans ((MemExcept.of_mem_eq hmt2_s1 _).trans ((hmemt3.mono fun a ha => by
        rcases ha with rfl|rfl <;> exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))))))).trans
        ((hmemt4.mono fun _ h => Or.inl h).trans (MemExcept.of_mem_eq hmf _)))),
      by rw [hBsf_t4]; exact hinvt4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hBsf_t4]; exact hinvt4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      by rw [ite_eq_right hlt29, hBsf_t4, ← hBt3_s]; exact hexec_t4⟩

/-! ## 5. Concrete `aeps_op_lll` (`2778..2779`) and `aeps_decode_op` (`2756..2772`) -/

/-- Concrete `aeps_do_lll` (`2778..2779`): calls `BlockLLL.run_block_lll` on `[a, c)`,
returns to `lbl_aeps_lp` (`2756`), preserves `AepsInv` (including `gsSqQ ≤ 2^55`,
`rowSqQ ≤ 2^108`, `T_ZERO`, `T_ONE`, `nBase`, `euBuf`, `H_SCHED_PTR`, `H_SCHED_REM`,
and `dataBase`), and establishes `OpSpec (.lll a c) (readB s bBase k) (readB sf bBase k)`. -/
theorem aeps_op_lll {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase a c : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hac : a < c) (hck : c ≤ k) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_do_lll))
    (hinv : AepsInv ctx s)
    (h264 : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (h272 : rdW s (sb + 272) = BitVec.ofNat 64 c)
    (hred_pre : ∀ r (hr : r < a), ∀ l, l < r →
      2 * |minorB (gramMat (readB s bBase k)) l r l| ≤ bD (gramMat (readB s bBase k)) (l + 1))
    (hwin : ∀ (B : Fin k → Fin k → Int) (i : Nat) (hi : i < c),
      SameRowLat (readB s bBase k) B → (Matrix.of B).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59) →
      BlllBdBounds B →
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, B r col = readB s bBase k r col) →
      (∀ r (hr : r < k), a ≤ r → r < c →
        rowSqQ B r hr ≤ 9 * (2 : ℚ) ^ 59 ∨
        ∀ col : Fin k, B ⟨r, hr⟩ col = readB s bBase k ⟨r, hr⟩ col) →
      (∀ r (hr : r < i), ∀ l, l < r →
        2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) →
      (∀ t, a + 1 ≤ t → t < i →
        (99 : Int) * bD (gramMat B) t ^ 2 -
          (100 : Int) * minorB (gramMat B) (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1))) →
      (∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 108) →
      SrRowCert B i (by omega)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (2 + cBlockLLL k L) (2 + cBlockLLL k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
      AepsInv ctx sf ∧
      rdW sf (sb + 288) = rdW s (sb + 288) ∧
      rdW sf (sb + 296) = rdW s (sb + 296) ∧
      (∀ r (hr : r < c), ∀ l, l < r →
        2 * |minorB (gramMat (readB sf bBase k)) l r l| ≤ bD (gramMat (readB sf bBase k)) (l + 1)) ∧
      (∀ t, a + 1 ≤ t → t < c →
        (99 : Int) * bD (gramMat (readB sf bBase k)) t ^ 2 -
          (100 : Int) * minorB (gramMat (readB sf bBase k)) (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB sf bBase k)) (t + 1) * bD (gramMat (readB sf bBase k)) (t - 1))) ∧
      (∀ r col, r < k → col ≤ r →
        getS sf (triAddr mBase L r col) L = minorB (gramMat (readB sf bBase k)) col r col) ∧
      SameRowLat (readB s bBase k) (readB sf bBase k) ∧
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k,
        readB sf bBase k r col = readB s bBase k r col) ∧
      OpSpec k hermiteR (.lll a c) (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ := by
  have hL30 := ctx.hL30; have hk33 := ctx.hk33
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 48 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; rw [hL30] at this ⊢; omega
  -- 2778: JAL x1 lbl_block_lll (1061), ret 2779
  obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ :=
    step_jal_ex (regions := regions) (s := s) (idx := lbl_aeps_do_lll) (target := lbl_block_lll)
      (by unfold lbl_aeps_do_lll; omega) hpc dec_2778 (pc_jal_bwd (off := 2090284) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hB1 : readB s1 bBase k = readB s bBase k := readB_of_mem_eq hm1
  -- Call BlockLLL.run_block_lll
  obtain ⟨s2, r2, hpc2, hreg2, hmem2, htone2, hrows_out, hsame, _, hdet2, hgs2, hbd2, hred2, hlov2, hgsrat2, hrows2, hM2, hunim2⟩ :=
    run_block_lll (regions := regions) (s := s1) (ret := 2779)
      ctx.hb ctx.hm
      (by simpa using aeps_tb_slot ctx.htb 0 2 (by decide)) (aeps_tb_slot ctx.htb 2 2 (by decide))
      (aeps_tb_slot ctx.htb 4 2 (by decide)) (aeps_tb_slot ctx.htb 6 3 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 9 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 10 1 (by decide))
      (aeps_tb_slot ctx.htb 11 2 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 13 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 14 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 15 1 (by decide))
      ctx.h_tone
      (by simpa using aeps_tb_slot ctx.htb 31 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 32 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 33 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 34 1 (by decide))
      (aeps_tb_slot ctx.htb 36 2 (by decide)) (aeps_tb_slot ctx.htb 38 2 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 40 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 42 1 (by decide))
      (aeps_tb_slot ctx.htb 43 2 (by decide))
      ctx.hhdr.toHdrOk
      (ctx.hhdr.sub (off := 33) (n := 1) (by decide) |>.toRead)
      (ctx.hhdr.sub (off := 34) (n := 1) (by decide) |>.toRead)
      (ctx.hhdr.sub (off := 47) (n := 1) (by decide))
      (ctx.hhdr.sub (off := 48) (n := 1) (by decide))
      hL30 hac hck hk33 (by omega)
      (ctx.hb_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
      ctx.hb_hdr ctx.hb_m
      (ctx.hm_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
      ctx.hm_hdr
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr h))
      (by rw [hB1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hB1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hB1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hB1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (by rw [hB1]; exact hred_pre)
      (by rw [hB1]; exact hwin)
      (by rw [getS_of_mem_eq hm1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hpc1 hx1_1
      ((hr1 .x8 (by decide)).trans hinv.1)
      ((hr1 .x9 (by decide)).trans hinv.2.1)
      ((hr1 .x18 (by decide)).trans hinv.2.2.1)
      ((hr1 .x19 (by decide)).trans hinv.2.2.2.1)
      ((hr1 .x21 (by decide)).trans hinv.2.2.2.2.1)
      ((hr1 .x22 (by decide)).trans hinv.2.2.2.2.2.1)
      ((hr1 .x24 (by decide)).trans hinv.2.2.2.2.2.2.2.1)
      ((hr1 .x25 (by decide)).trans hinv.2.2.2.2.2.2.2.2.1)
      ((hr1 .x26 (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1)
      ((hr1 .x27 (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1)
      (by simp [rdW, MachineState.getMem, hm1]; exact h264)
      (by simp [rdW, MachineState.getMem, hm1]; exact h272)
  -- 2779: JAL x0 lbl_aeps_lp (2756)
  obtain ⟨sf, r3, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (s := s2) (idx := 2779) (target := lbl_aeps_lp)
      (by omega) hpc2 dec_2779 (pc_jal_bwd (off := 2097060) (by decide) (by decide) (by omega) (by decide))
  have hm_sf_2 : sf.mem = s2.mem := hmf
  have hB_sf_2 : readB sf bBase k = readB s2 bBase k := readB_of_mem_eq hm_sf_2
  have hcs : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r := fun r hr h1 =>
    (hrf r).trans ((hreg2 r hr).trans (hr1 r h1))
  have hmem_s_sf : MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) :=
    (MemExcept.of_mem_eq hm1 _).trans ((hmem2.mono fun _ ha => by
      rcases ha with rfl | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
      · exact blockLLLMod_to_aepsMod hL30 h).trans (MemExcept.of_mem_eq hm_sf_2 _))
  have hkeep_hdr : ∀ off, (off = 280 ∨ off = 288 ∨ off = 296 ∨ off = 368) →
      rdW sf (sb + off) = rdW s (sb + off) := fun off hoff => by
    rw [show rdW sf (sb + off) = rdW s2 (sb + off) by simp only [rdW, MachineState.getMem, hm_sf_2],
        hmem2 (sb + off) (by omega) (by
          rcases hoff with rfl|rfl|rfl|rfl <;>
            (rintro (h|h|h|h|h|h|h|h) <;> first
              | omega
              | (rcases ctx.hb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.hm_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases h with h|h|h|h|h|h|h|h <;> first | omega | (have hsb := bareissHdr_in_sb h; simp only [InRange] at hsb; omega)))),
        show rdW s1 (sb + off) = rdW s (sb + off) by simp only [rdW, MachineState.getMem, hm1]]
  have hkeep_data : ∀ off, off + 7 < dataLen → rdW sf (dataBase + off) = image.dataWord off := fun off ho =>
    (hmem_s_sf (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega)
      (fun hmod => by have := ctx.hdata_disj _ hmod; omega)).trans
      (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho)
  refine ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3) |>.mono (by omega) (by omega),
    hpcf, hcs, hmem_s_sf,
    ⟨(hcs .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1,
     (hcs .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1,
     (hcs .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1,
     (hcs .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1,
     (hcs .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1,
     (hcs .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1,
     (hcs .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1,
     (hcs .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1,
     (hcs .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1,
     (hcs .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1,
     (hcs .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
     (hkeep_hdr 280 (Or.inl rfl)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.1,
     (hkeep_hdr 368 (Or.inr (Or.inr (Or.inr rfl)))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_congr fun l hl => hmem_s_sf (tb + 28 * (8 * L) + 8 * l) (by omega) (by rintro (h|h|h|h|h|h|h) <;> first | (rcases ctx.hb_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.hm_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.hn_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.he_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.heu_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (omega) | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_congr fun l hl => hmem_s_sf (tb + 28 * (8 * L) + 8 * l) (by omega) (by rintro (h|h|h|h|h|h|h) <;> first | (rcases ctx.hb_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.hm_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.hn_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.he_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.heu_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (omega) | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_of_mem_eq hm_sf_2).trans htone2,
     hkeep_data,
     by rw [hB_sf_2]; exact hdet2,
     by rw [hB_sf_2]; exact hgs2,
     ⟨by rw [hB_sf_2]; exact hbd2, by rw [hB_sf_2]; exact hrows2⟩⟩,
    hkeep_hdr 288 (Or.inr (Or.inl rfl)),
    hkeep_hdr 296 (Or.inr (Or.inr (Or.inl rfl))),
    by rw [hB_sf_2]; exact hred2,
    by rw [hB_sf_2]; exact hlov2,
    fun r col hr hcol => by rw [getS_of_mem_eq hm_sf_2, hB_sf_2]; exact hM2 r col hr hcol,
    by rw [hB_sf_2, ← hB1]; exact hsame,
    fun r hr col => by rw [hB_sf_2, ← hB1]; exact hrows_out r hr col,
    by
      apply opSpec_lll_of_blll_lovasz (by rw [hB_sf_2, ← hB1]; exact hunim2)
      intro i j hai hij hjc hi hj
      rw [hB_sf_2, gsNormSq_transpose_eq (readB s2 bBase k) hdet2 ⟨i, hi⟩,
          gsNormSq_transpose_eq (readB s2 bBase k) hdet2 ⟨j, hj⟩]
      have hq := hgsrat2 i j hai hij.le hjc
      have hr : ((gsSqQ (readB s2 bBase k) i hi : ℚ) : ℝ) ≤
          (((50 / 37 : ℚ) ^ (j - i) * gsSqQ (readB s2 bBase k) j hj : ℚ) : ℝ) := by exact_mod_cast hq
      simpa using hr⟩

/-- Generalized `aeps_do_lll` (`2778..2779`) parameterized by `{M_gs : ℚ}` (`0 ≤ M_gs ≤ 2^59`),
calling `BlockLLL.run_block_lll_gen` and exporting `∀ t ht, gsSqQ (readB sf bBase k) t ht ≤ M_gs`. -/
theorem aeps_op_lll_gen {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase a c : Nat}
    {M_gs : ℚ} (hM_gs_nn : 0 ≤ M_gs) (hM_gs_le : M_gs ≤ (2 : ℚ) ^ 59)
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hac : a < c) (hck : c ≤ k) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_do_lll))
    (hinv : AepsInv ctx s)
    (hgs0 : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ M_gs)
    (h264 : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (h272 : rdW s (sb + 272) = BitVec.ofNat 64 c)
    (hred_pre : ∀ r (hr : r < a), ∀ l, l < r →
      2 * |minorB (gramMat (readB s bBase k)) l r l| ≤ bD (gramMat (readB s bBase k)) (l + 1))
    (hwin : ∀ (B : Fin k → Fin k → Int) (i : Nat) (hi : i < c),
      SameRowLat (readB s bBase k) B →
      HermiteSVP.Compose.UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of B)ᵀ a c →
      (Matrix.of B).det ≠ 0 →
      (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs) →
      BlllBdBounds B →
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, B r col = readB s bBase k r col) →
      (∀ r (hr : r < k), a ≤ r → r < c →
        rowSqQ B r hr ≤ (1 + ((c - 1 : Nat) : ℚ) / 4) * M_gs ∨
        ∀ col : Fin k, B ⟨r, hr⟩ col = readB s bBase k ⟨r, hr⟩ col) →
      (∀ r (hr : r < i), ∀ l, l < r →
        2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1)) →
      (∀ t, a + 1 ≤ t → t < i →
        (99 : Int) * bD (gramMat B) t ^ 2 -
          (100 : Int) * minorB (gramMat B) (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1))) →
      (∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 108) →
      SrRowCert B i (by omega)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (2 + cBlockLLL k L) (2 + cBlockLLL k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
      AepsInv ctx sf ∧
      rdW sf (sb + 288) = rdW s (sb + 288) ∧
      rdW sf (sb + 296) = rdW s (sb + 296) ∧
      (∀ r (hr : r < c), ∀ l, l < r →
        2 * |minorB (gramMat (readB sf bBase k)) l r l| ≤ bD (gramMat (readB sf bBase k)) (l + 1)) ∧
      (∀ t, a + 1 ≤ t → t < c →
        (99 : Int) * bD (gramMat (readB sf bBase k)) t ^ 2 -
          (100 : Int) * minorB (gramMat (readB sf bBase k)) (t - 1) t (t - 1) ^ 2 ≤
          (100 : Int) * (bD (gramMat (readB sf bBase k)) (t + 1) * bD (gramMat (readB sf bBase k)) (t - 1))) ∧
      (∀ r col, r < k → col ≤ r →
        getS sf (triAddr mBase L r col) L = minorB (gramMat (readB sf bBase k)) col r col) ∧
      SameRowLat (readB s bBase k) (readB sf bBase k) ∧
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k,
        readB sf bBase k r col = readB s bBase k r col) ∧
      OpSpec k hermiteR (.lll a c) (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ ∧
      (∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ M_gs) ∧
      (∀ M_win : ℚ, (∀ t (ht : t < k), a ≤ t → t < c → gsSqQ (readB s bBase k) t ht ≤ M_win) →
        ∀ t (ht : t < k), a ≤ t → t < c → gsSqQ (readB sf bBase k) t ht ≤ M_win) := by
  have hL30 := ctx.hL30; have hk33 := ctx.hk33
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 48 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; rw [hL30] at this ⊢; omega
  obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ :=
    step_jal_ex (regions := regions) (s := s) (idx := lbl_aeps_do_lll) (target := lbl_block_lll)
      (by unfold lbl_aeps_do_lll; omega) hpc dec_2778 (pc_jal_bwd (off := 2090284) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hB1 : readB s1 bBase k = readB s bBase k := readB_of_mem_eq hm1
  obtain ⟨s2, r2, hpc2, hreg2, hmem2, htone2, hrows_out, hsame, _, hdet2, hgs2, hbd2, hred2, hlov2, hgsrat2, hrows2, hM2, hunim2, hgswin2⟩ :=
    run_block_lll_gen (regions := regions) (s := s1) (ret := 2779) hM_gs_nn hM_gs_le
      ctx.hb ctx.hm
      (by simpa using aeps_tb_slot ctx.htb 0 2 (by decide)) (aeps_tb_slot ctx.htb 2 2 (by decide))
      (aeps_tb_slot ctx.htb 4 2 (by decide)) (aeps_tb_slot ctx.htb 6 3 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 9 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 10 1 (by decide))
      (aeps_tb_slot ctx.htb 11 2 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 13 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 14 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 15 1 (by decide))
      ctx.h_tone
      (by simpa using aeps_tb_slot ctx.htb 31 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 32 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 33 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 34 1 (by decide))
      (aeps_tb_slot ctx.htb 36 2 (by decide)) (aeps_tb_slot ctx.htb 38 2 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 40 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 42 1 (by decide))
      (aeps_tb_slot ctx.htb 43 2 (by decide))
      ctx.hhdr.toHdrOk
      (ctx.hhdr.sub (off := 33) (n := 1) (by decide) |>.toRead)
      (ctx.hhdr.sub (off := 34) (n := 1) (by decide) |>.toRead)
      (ctx.hhdr.sub (off := 47) (n := 1) (by decide))
      (ctx.hhdr.sub (off := 48) (n := 1) (by decide))
      hL30 hac hck hk33 (by omega)
      (ctx.hb_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
      ctx.hb_hdr ctx.hb_m
      (ctx.hm_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
      ctx.hm_hdr
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr h))
      (by rw [hB1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hB1]; exact hgs0)
      (by rw [hB1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hB1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (by rw [hB1]; exact hred_pre)
      (by rw [hB1]; exact hwin)
      (by rw [getS_of_mem_eq hm1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hpc1 hx1_1
      ((hr1 .x8 (by decide)).trans hinv.1)
      ((hr1 .x9 (by decide)).trans hinv.2.1)
      ((hr1 .x18 (by decide)).trans hinv.2.2.1)
      ((hr1 .x19 (by decide)).trans hinv.2.2.2.1)
      ((hr1 .x21 (by decide)).trans hinv.2.2.2.2.1)
      ((hr1 .x22 (by decide)).trans hinv.2.2.2.2.2.1)
      ((hr1 .x24 (by decide)).trans hinv.2.2.2.2.2.2.2.1)
      ((hr1 .x25 (by decide)).trans hinv.2.2.2.2.2.2.2.2.1)
      ((hr1 .x26 (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1)
      ((hr1 .x27 (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1)
      (by simp [rdW, MachineState.getMem, hm1]; exact h264)
      (by simp [rdW, MachineState.getMem, hm1]; exact h272)
  obtain ⟨sf, r3, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (s := s2) (idx := 2779) (target := lbl_aeps_lp)
      (by omega) hpc2 dec_2779 (pc_jal_bwd (off := 2097060) (by decide) (by decide) (by omega) (by decide))
  have hm_sf_2 : sf.mem = s2.mem := hmf
  have hB_sf_2 : readB sf bBase k = readB s2 bBase k := readB_of_mem_eq hm_sf_2
  have hcs : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r := fun r hr h1 =>
    (hrf r).trans ((hreg2 r hr).trans (hr1 r h1))
  have hmem_s_sf : MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) :=
    (MemExcept.of_mem_eq hm1 _).trans ((hmem2.mono fun _ ha => by
      rcases ha with rfl | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
      · exact blockLLLMod_to_aepsMod hL30 h).trans (MemExcept.of_mem_eq hm_sf_2 _))
  have hkeep_hdr : ∀ off, (off = 280 ∨ off = 288 ∨ off = 296 ∨ off = 368) →
      rdW sf (sb + off) = rdW s (sb + off) := fun off hoff => by
    rw [show rdW sf (sb + off) = rdW s2 (sb + off) by simp only [rdW, MachineState.getMem, hm_sf_2],
        hmem2 (sb + off) (by omega) (by
          rcases hoff with rfl|rfl|rfl|rfl <;>
            (rintro (h|h|h|h|h|h|h|h) <;> first
              | omega
              | (rcases ctx.hb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.hm_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases h with h|h|h|h|h|h|h|h <;> first | omega | (have hsb := bareissHdr_in_sb h; simp only [InRange] at hsb; omega)))),
        show rdW s1 (sb + off) = rdW s (sb + off) by simp only [rdW, MachineState.getMem, hm1]]
  have hkeep_data : ∀ off, off + 7 < dataLen → rdW sf (dataBase + off) = image.dataWord off := fun off ho =>
    (hmem_s_sf (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega)
      (fun hmod => by have := ctx.hdata_disj _ hmod; omega)).trans
      (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho)
  refine ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3) |>.mono (by omega) (by omega),
    hpcf, hcs, hmem_s_sf,
    ⟨(hcs .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1,
     (hcs .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1,
     (hcs .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1,
     (hcs .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1,
     (hcs .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1,
     (hcs .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1,
     (hcs .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1,
     (hcs .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1,
     (hcs .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1,
     (hcs .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1,
     (hcs .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
     (hkeep_hdr 280 (Or.inl rfl)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.1,
     (hkeep_hdr 368 (Or.inr (Or.inr (Or.inr rfl)))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_congr fun l hl => hmem_s_sf (tb + 28 * (8 * L) + 8 * l) (by omega) (by rintro (h|h|h|h|h|h|h) <;> first | (rcases ctx.hb_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.hm_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.hn_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.he_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.heu_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (omega) | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_congr fun l hl => hmem_s_sf (tb + 28 * (8 * L) + 8 * l) (by omega) (by rintro (h|h|h|h|h|h|h) <;> first | (rcases ctx.hb_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.hm_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.hn_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.he_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.heu_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (omega) | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_of_mem_eq hm_sf_2).trans htone2,
     hkeep_data,
     by rw [hB_sf_2]; exact hdet2,
     fun t ht => by rw [hB_sf_2]; exact (hgs2 t ht).trans hM_gs_le,
     ⟨by rw [hB_sf_2]; exact hbd2, by rw [hB_sf_2]; exact hrows2⟩⟩,
    hkeep_hdr 288 (Or.inr (Or.inl rfl)),
    hkeep_hdr 296 (Or.inr (Or.inr (Or.inl rfl))),
    by rw [hB_sf_2]; exact hred2,
    by rw [hB_sf_2]; exact hlov2,
    fun r col hr hcol => by rw [getS_of_mem_eq hm_sf_2, hB_sf_2]; exact hM2 r col hr hcol,
    by rw [hB_sf_2, ← hB1]; exact hsame,
    fun r hr col => by rw [hB_sf_2, ← hB1]; exact hrows_out r hr col,
    by
      apply opSpec_lll_of_blll_lovasz (by rw [hB_sf_2, ← hB1]; exact hunim2)
      intro i j hai hij hjc hi hj
      rw [hB_sf_2, gsNormSq_transpose_eq (readB s2 bBase k) hdet2 ⟨i, hi⟩,
          gsNormSq_transpose_eq (readB s2 bBase k) hdet2 ⟨j, hj⟩]
      have hq := hgsrat2 i j hai hij.le hjc
      have hr : ((gsSqQ (readB s2 bBase k) i hi : ℚ) : ℝ) ≤
          (((50 / 37 : ℚ) ^ (j - i) * gsSqQ (readB s2 bBase k) j hj : ℚ) : ℝ) := by exact_mod_cast hq
      simpa using hr,
    fun t ht => by rw [hB_sf_2]; exact hgs2 t ht,
    fun M_win hwin_s t ht h1 h2 => by
      rw [hB_sf_2]
      exact hgswin2 M_win (fun u hu hu1 hu2 => by rw [hB1]; exact hwin_s u hu hu1 hu2) t ht h1 h2⟩

/-! ## 6. Concrete `aeps_op_primal` (`2780..2787`), `aeps_op_dual` (`2773..2777`), and `aeps_small_path` (`2732..2744`) -/

/-- Exact Bareiss cycle bound matching `GenBareiss.run_bareiss_gs`. -/
def cBareissExact (k L : Nat) : Nat :=
  20 + k * (76 + 16 * L + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))) +
    bmISum k 0 k * (32 + 8 * L) +
    bmLSum k 0 k * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L))

/-- Shared Bareiss GS call wrapper preserving `AepsInv` and `sb[264..384]`. -/
theorem aeps_call_bareiss {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase callIdx retIdx : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hcall : callIdx < codeLen) (hret : 4096 + 4 * retIdx < 2 ^ 64)
    (hret_eq : callIdx + 1 = retIdx)
    {off : BitVec 21}
    (hdec : (image.code[callIdx]?).bind decodeInstruction = some (.base (.JAL .x1 off)))
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * callIdx))
    (hjal_pc : BitVec.ofNat 64 (4096 + 4 * callIdx) + BitVec.signExtend 64 off =
      BitVec.ofNat 64 (4096 + 4 * lbl_bareiss_gs))
    (hinv : AepsInv ctx s)
    (hpbnd : ∀ i j n, (hi : i < k) → (hj : j ≤ i) → n ≤ k →
      |∑ t : Fin k, if t.val < n then
        (readB s bBase k ⟨i, hi⟩ t) * (readB s bBase k ⟨j, Nat.lt_of_le_of_lt hj hi⟩ t) else 0| < 2 ^ (64 * L - 1))
    (hmbnd : ∀ t r c, t ≤ k → r < k → c < k →
      |minorB (gramMat (readB s bBase k)) t r c| < 2 ^ (64 * L - 1)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (1 + cBareissExact k L) (1 + cBareissExact k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * retIdx) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
      AepsInv ctx sf ∧
      readB sf bBase k = readB s bBase k ∧
      rdW sf (sb + 264) = rdW s (sb + 264) ∧
      rdW sf (sb + 272) = rdW s (sb + 272) ∧
      rdW sf (sb + 288) = rdW s (sb + 288) ∧
      rdW sf (sb + 296) = rdW s (sb + 296) ∧
      (∀ i j, i < k → j ≤ i →
        getS sf (triAddr mBase L i j) L = minorB (gramMat (readB s bBase k)) j i j) := by
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 48 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; nlinarith
  obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ :=
    step_jal_ex (regions := regions) (s := s) (idx := callIdx) (target := lbl_bareiss_gs)
      (by unfold codeLen at hcall; omega) hpc hdec hjal_pc (by decide)
  have hB1 : readB s1 bBase k = readB s bBase k := by
    funext r c; simp [readB, rdW, MachineState.getMem, hm1]
  have hx1_ret : s1.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * retIdx) := by
    rw [hx1_1, ← hret_eq]
  obtain ⟨sf, r2, hpcf, hreg2, hmem2, hM2⟩ :=
    run_bareiss_gs (regions := regions) (s := s1) (ret := retIdx)
      ctx.hb.toRead ctx.hm
      (by simpa using aeps_tb_slot ctx.htb 0 2 (by decide)) (aeps_tb_slot ctx.htb 2 2 (by decide))
      (aeps_tb_slot ctx.htb 4 2 (by decide))
      (by rw [show tb + 6 * (8 * L) = tb + 8 * (6 * L) by ring]; exact ctx.htb.sub (off := 6 * L) (n := L + 1) (by omega))
      (by simpa using aeps_tb_slot ctx.htb 9 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 10 1 (by decide))
      (aeps_tb_slot ctx.htb 11 2 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 13 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 14 1 (by decide))
      ctx.h_tone
      (by simpa using aeps_tb_slot ctx.htb 31 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 32 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 33 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 34 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 40 1 (by decide))
      ctx.hhdr.toHdrOk (by omega) (by omega) (by omega) hret
      (ctx.hb_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
      (ctx.hb_hdr.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
      ctx.hb_m
      (ctx.hm_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
      (ctx.hm_hdr.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (by rw [hB1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [getS_of_mem_eq hm1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by simpa [hB1] using hpbnd)
      (by simpa [hB1] using hmbnd)
      hpc1 hx1_ret
      ((hr1 .x8 (by decide)).trans hinv.1)
      ((hr1 .x9 (by decide)).trans hinv.2.1)
      ((hr1 .x18 (by decide)).trans hinv.2.2.1)
      ((hr1 .x19 (by decide)).trans hinv.2.2.2.1)
      ((hr1 .x21 (by decide)).trans hinv.2.2.2.2.1)
      ((hr1 .x22 (by decide)).trans hinv.2.2.2.2.2.1)
      ((hr1 .x24 (by decide)).trans hinv.2.2.2.2.2.2.2.1)
      ((hr1 .x27 (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1)
  have hB_sf : readB sf bBase k = readB s bBase k := by
    funext r c; have hle := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt
    change (rdW sf _).toInt = (rdW s _).toInt
    rw [hmem2 _ (by have := ctx.hb.lt_pow64; omega) (by
          rintro (h|h|h|h|h)
          · rcases ctx.hb_m with h1|h1 <;> simp only [InRange] at h <;> omega
          · rcases ctx.hb_tb with h1|h1 <;> simp only [InRange] at h <;> omega
          · rcases ctx.hb_tb with h1|h1 <;> simp only [InRange] at h <;> omega
          · rcases ctx.hb_tb with h1|h1 <;> simp only [InRange] at h <;> omega
          · have hsb := bareissHdr_in_sb h; rcases ctx.hb_hdr with h1|h1 <;> simp only [InRange] at hsb <;> omega)]
    exact congrFun (congrFun hB1 r) c
  have hmem_s_sf : MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) :=
    (MemExcept.of_mem_eq hm1 _).trans (hmem2.mono fun _ ha => bareissMod_to_aepsMod hL30 ha)
  have hkeep_hdr : ∀ off, (off = 264 ∨ off = 272 ∨ off = 280 ∨ off = 288 ∨ off = 296 ∨ off = 368) →
      rdW sf (sb + off) = rdW s (sb + off) := fun off hoff => by
    rw [hmem2 (sb + off) (by omega) (by
      rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;>
        (rintro (h|h|h|h|h) <;> first
          | (rcases ctx.hm_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
          | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
          | (have hsb := bareissHdr_in_sb h; simp only [InRange] at hsb; omega)))]
    simp [rdW, MachineState.getMem, hm1]
  have hcs : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r := fun r hr h1 =>
    (hreg2 r hr).trans (hr1 r h1)
  have hkeep_tb : ∀ slot w, (slot = 28 ∧ w = 1) ∨ (slot = 28 ∧ w = 2) ∨ (slot = 30 ∧ w = 1) →
      getS sf (tb + slot * (8 * L)) (w * L) = getS s (tb + slot * (8 * L)) (w * L) := fun slot w hw =>
    getS_congr fun l hl => by
      have htb_lt' : tb + 48 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; rw [hL30] at this ⊢; omega
      rw [hmem2 (tb + slot * (8 * L) + 8 * l) (by rcases hw with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> omega) (by
        rintro (h|h|h|h|h)
        · rcases ctx.hm_tb with h1|h1 <;> simp only [InRange] at h <;> rcases hw with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> omega
        · simp only [InRange] at h; rcases hw with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> omega
        · simp only [InRange] at h; rcases hw with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> omega
        · simp only [InRange] at h; rcases hw with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> omega
        · have hsb := bareissHdr_in_sb h; rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at hsb <;> rcases hw with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> omega)]
      simp [rdW, MachineState.getMem, hm1]
  exact ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo r2).mono (by unfold cBareissExact; omega) (by unfold cBareissExact; omega),
    hpcf, hcs, hmem_s_sf,
    ⟨(hcs .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1,
     (hcs .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1,
     (hcs .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1,
     (hcs .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1,
     (hcs .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1,
     (hcs .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1,
     (hcs .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1,
     (hcs .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1,
     (hcs .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1,
     (hcs .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1,
     (hcs .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
     (hkeep_hdr 280 (Or.inr (Or.inr (Or.inl rfl)))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.1,
     (hkeep_hdr 368 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (show getS sf (tb + 28 * (8 * L)) L = getS s (tb + 28 * (8 * L)) L by simpa using hkeep_tb 28 1 (Or.inl ⟨rfl, rfl⟩)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (show getS sf (tb + 28 * (8 * L)) (2 * L) = getS s (tb + 28 * (8 * L)) (2 * L) by simpa using hkeep_tb 28 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (show getS sf (tb + 30 * (8 * L)) L = getS s (tb + 30 * (8 * L)) L by simpa using hkeep_tb 30 1 (Or.inr (Or.inr ⟨rfl, rfl⟩))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     fun off ho => (hmem_s_sf (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega)
       (fun hmod => by have := ctx.hdata_disj _ hmod; omega)).trans
       (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho),
     by rw [hB_sf]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [hB_sf]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [hB_sf]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    hB_sf,
    hkeep_hdr 264 (Or.inl rfl),
    hkeep_hdr 272 (Or.inr (Or.inl rfl)),
    hkeep_hdr 288 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    hkeep_hdr 296 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    by simpa [hB1] using hM2⟩

/-- Helper: `rowSqQ ≤ 2^108` and `gsSqQ ≤ 2^55` imply Bareiss partial-dot and minor bounds
for `L = 30` (`2^(64 * L - 1) = 2^1919`). -/
theorem aeps_bareiss_bounds {k L : Nat} (B : Fin k → Fin k → Int)
    (hL30 : L = 30) (hk33 : k ≤ 33) (hdet : (Matrix.of B).det ≠ 0)
    (hbd : BlllBdBounds B)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 108) :
    (∀ i j n, (hi : i < k) → (hj : j ≤ i) → n ≤ k →
      |∑ t : Fin k, if t.val < n then B ⟨i, hi⟩ t * B ⟨j, Nat.lt_of_le_of_lt hj hi⟩ t else 0| < 2 ^ (64 * L - 1)) ∧
    (∀ t r c, t ≤ k → r < k → c < k →
      |minorB (gramMat B) t r c| < 2 ^ (64 * L - 1)) := by
  rw [hL30]
  exact blll_bareiss_bounds B hdet hk33 hbd (fun r hr => (hrows r hr).trans (by norm_num))

private theorem not_aepsMod_tb_zero_one {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    {a : Nat} (ha : InRange a (tb + 28 * (8 * L)) (tb + 31 * (8 * L))) :
    ¬AepsMod bBase mBase nBase eBase euBuf k L sb tb a := by
  have hL30 := ctx.hL30
  simp only [AepsMod, InRange] at ha ⊢
  rintro (h|h|h|h|h|h|h)
  · rcases ctx.hb_tb with h1|h1 <;> omega
  · rcases ctx.hm_tb with h1|h1 <;> omega
  · rcases ctx.hn_tb with h1|h1 <;> omega
  · rcases ctx.he_tb with h1|h1 <;> omega
  · rcases ctx.heu_tb with h1|h1 <;> omega
  · omega
  · rcases ctx.htb_hdr with h1|h1 <;> omega

private theorem not_aepsMod_sb256 {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase) :
    ¬AepsMod bBase mBase nBase eBase euBuf k L sb tb (sb + 256) := by
  have hL30 := ctx.hL30
  simp only [AepsMod, InRange]
  rintro (h|h|h|h|h|h|h)
  · rcases ctx.hb_hdr with h1|h1 <;> omega
  · rcases ctx.hm_hdr with h1|h1 <;> omega
  · rcases ctx.hn_hdr with h1|h1 <;> omega
  · rcases ctx.he_hdr with h1|h1 <;> omega
  · rcases ctx.heu_hdr with h1|h1 <;> omega
  · rcases ctx.htb_hdr with h1|h1 <;> omega
  · omega

private theorem srRowHdr_in_sb {sb a : Nat} (h : SrRowHdr sb a) :
    InRange a sb (sb + 256) := by
  rcases h with rfl|rfl|rfl|rfl|h|h
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact bareissHdr_in_sb h
  · rcases h with rfl|rfl|h <;> simp only [InRange] at * <;> omega

private theorem sameRowLat_of_unimodular {k a c : Nat} (B : Fin k → Fin k → Int)
    {U : Matrix (Fin k) (Fin k) Int} (hU : IsWindowUnimodular k a c U) :
    SameRowLat B (rowTr B U) := by
  constructor
  · intro i; exact ⟨fun j => U j i, fun r => by simp [rowTr]⟩
  · intro i
    let V : Matrix (Fin k) (Fin k) Int := U.det • U.adjugate
    have hUV : U * V = 1 := by
      dsimp only [V]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
      have hsq : U.det * U.det = 1 := by
        rcases (abs_eq (by norm_num : (0 : Int) ≤ 1)).mp hU.det_abs_one with h | h <;> rw [h] <;> norm_num
      rw [hsq, one_smul]
    refine ⟨fun j => V j i, fun r => ?_⟩
    exact (calc ∑ j : Fin k, V j i * rowTr B U j r
        = ∑ j : Fin k, V j i * ∑ t : Fin k, U t j * B t r := rfl
      _ = ∑ j : Fin k, ∑ t : Fin k, U t j * V j i * B t r :=
          Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Fin k, ∑ j : Fin k, U t j * V j i * B t r := Finset.sum_comm
      _ = ∑ t : Fin k, (U * V) t i * B t r :=
          Finset.sum_congr rfl fun t _ => by rw [← Finset.sum_mul, Matrix.mul_apply]
      _ = B i r := by rw [hUV]; simp [Matrix.one_apply]).symm

set_option maxHeartbeats 400000 in
/-- Concrete `aeps_do_primal` (`2780..2787`):
`bareiss_gs` → `primal_block_enum(a, c)` → `primal_euclid_insert(a, c)` → `bareiss_gs` →
`sb[384] := a` → `sr_row(a)` → `JAL lbl_aeps_lp`.
Takes `hpost_bounds` discharging `gsSqQ ≤ 2^55` and `rowSqQ ≤ 2^108` after Euclid insertion
(proven immediately from `EuclidAsm`'s `S_x * M_B` Lyapunov bound + `EuclidBounds.primal_coeff_le_3275_and_sum_le_9821`). -/
theorem aeps_op_primal_step {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase a c M_B : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hac : a < c) (hck : c ≤ k) (hd16 : c - a ≤ 16)
    (hΦ_lt : 9821 * M_B < 2 ^ 63)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_do_primal))
    (hinv : AepsInv ctx s)
    (h264 : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (h272 : rdW s (sb + 272) = BitVec.ofNat 64 c)
    (hred_win : ∀ t, a + 1 ≤ t → t < c →
      2 * |minorB (gramMat (readB s bBase k)) (t - 1) t (t - 1)| ≤ bD (gramMat (readB s bBase k)) t)
    (hred_all : ∀ r l, a ≤ l → l < r → r < c →
      2 * |minorB (gramMat (readB s bBase k)) l r l| ≤ bD (gramMat (readB s bBase k)) (l + 1))
    (hlov_win : ∀ t, a + 1 ≤ t → t < c →
      (99 : Int) * bD (gramMat (readB s bBase k)) t ^ 2 -
        (100 : Int) * minorB (gramMat (readB s bBase k)) (t - 1) t (t - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat (readB s bBase k)) (t + 1) * bD (gramMat (readB s bBase k)) (t - 1)))
    (hB_bnd : ∀ r col : Fin k, a ≤ r.val → r.val < c → (readB s bBase k r col).natAbs ≤ M_B)
    (heu_fit : ∀ B' : Fin k → Fin k → Int,
      (∀ r col : Fin k, a ≤ r.val → r.val < c → (B' r col).natAbs ≤ 9821 * M_B) →
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, B' r col = readB s bBase k r col) →
      (Matrix.of B').det ≠ 0 →
      (∃ x : Nat → Int,
        HermiteSVP.EuclidGS.IsPrimalEuclidChain k a (c - 1) (readB s bBase k) B' x ∧
        primalSqNormQ (readB s bBase k) a c x ≤ gsSqQ (readB s bBase k) a (by omega)) →
      (∀ t (ht : t < k), gsSqQ B' t ht ≤ (2 : ℚ) ^ 59) ∧
      BlllBdBounds B' ∧
      (∀ r (hr : r < k), rowSqQ B' r hr ≤ (2 : ℚ) ^ 108))
    (hred_pre : ∀ B' : Fin k → Fin k → Int,
      (∀ r (hr : r < a), ∀ col : Fin k, B' ⟨r, by omega⟩ col = readB s bBase k ⟨r, by omega⟩ col) →
      (∃ (g : Int) (x : Nat → Int), g ≠ 0 ∧
        (∀ col : Fin k, g * B' ⟨a, by omega⟩ col =
          ∑ t ∈ Finset.Ico a c, if h : t < k then x t * readB s bBase k ⟨t, h⟩ col else 0) ∧
        primalSqNormQ (readB s bBase k) a c x ≤ gsSqQ (readB s bBase k) a (by omega)) →
      (∀ r (hr : r < a), ∀ l, l < r →
        2 * |minorB (gramMat B') l r l| ≤ bD (gramMat B') (l + 1)) ∧
      SrRowCert B' a (by omega)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf
        (15 + cBlllBareiss k L + (cPrimalBlockEnum (c - a) L + 16) +
          cPrimalEuclid k (c - a) + cBlllBareiss k L + cSrRow k L)
        (15 + cBlllBareiss k L + (cPrimalBlockEnum (c - a) L + 16) +
          cPrimalEuclid k (c - a) + cBlllBareiss k L + cSrRow k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
      AepsInv ctx sf ∧
      rdW sf (sb + 288) = rdW s (sb + 288) ∧
      rdW sf (sb + 296) = rdW s (sb + 296) ∧
      SameRowLat (readB s bBase k) (readB sf bBase k) ∧
      OpSpec k hermiteR (.primalSvp a c) (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ ∧
      (∀ r (hr : r ≤ a), ∀ l, l < r →
        2 * |minorB (gramMat (readB sf bBase k)) l r l| ≤ bD (gramMat (readB sf bBase k)) (l + 1)) ∧
      (∀ r : Fin k, (r.val < a ∨ c ≤ r.val) → ∀ col : Fin k, readB sf bBase k r col = readB s bBase k r col) ∧
      (∃ (B_eu : Fin k → Fin k → Int) (x : Nat → Int),
        (∀ r : Fin k, r.val ≠ a → ∀ col : Fin k, readB sf bBase k r col = B_eu r col) ∧
        (∀ m (hm : m ≤ k), bD (gramMat (readB sf bBase k)) m = bD (gramMat B_eu) m) ∧
        HermiteSVP.EuclidGS.IsPrimalEuclidChain k a (c - 1) (readB s bBase k) B_eu x ∧
        PrimalEuclidColBnd k a (c - 1) (readB s bBase k) B_eu x ∧
        primalSqNormQ (readB s bBase k) a c x ≤ gsSqQ (readB s bBase k) a (by omega) ∧
        (∀ y : Nat → Int, (∃ m, a ≤ m ∧ m < c ∧ y m ≠ 0) →
          primalSqNormQ (readB s bBase k) a c x ≤ primalSqNormQ (readB s bBase k) a c y) ∧
        (∃ g : Int, g ≠ 0 ∧ ∀ col : Fin k, g * B_eu ⟨a, by omega⟩ col =
          ∑ t ∈ Finset.Ico a c, if h : t < k then x t * readB s bBase k ⟨t, h⟩ col else 0)) := by
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 48 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; nlinarith
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith
  have hbnds0 := aeps_bareiss_bounds (readB s bBase k) hL30 hk33
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- 1. 2780: JAL bareiss_gs → 2781
  obtain ⟨b1, rb1, hpcb1, hregb1, hmemb1, hinvb1, hBb1, h264_b1, h272_b1, h288_b1, h296_b1, hMb1⟩ :=
    aeps_call_bareiss ctx (callIdx := 2780) (retIdx := 2781) (by decide) (by omega) rfl dec_2780 hpc
      (pc_jal_bwd (off := 2089124) (by decide) (by decide) (by omega) (by decide)) hinv hbnds0.1 hbnds0.2
  -- 2. 2781: JAL primal_block_enum → 2782
  obtain ⟨p0, rp0, hpcp0, hmp0, hx1_p0, hrp0⟩ :=
    step_jal_ex (regions := regions) (s := b1) (idx := 2781) (target := lbl_primal_block_enum)
      (by omega) hpcb1 dec_2781 (pc_jal_bwd (off := 2090864) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have hBp0 : readB p0 bBase k = readB s bBase k := (readB_of_mem_eq hmp0).trans hBb1
  have peCtx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c (readB s bBase k) :=
    { hb := ctx.hb.toRead
      hm := ctx.hm.toRead
      he := ctx.he
      htb := ctx.htb.sub (off := 0) (n := 47 * L) (by omega)
      h_tone := ctx.h_tone
      hhdr := ctx.hhdr
      hL30 := hL30
      hac := hac
      hck := hck
      hd16 := hd16
      hk33 := hk33
      he_tb := ctx.he_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega))
      he_hdr := ctx.he_hdr
      hm_e := ctx.hm_e
      hm_tb := ctx.hm_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega))
      hm_hdr := ctx.hm_hdr
      htb_hdr := ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr h)
      hdet := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hgs := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hrows := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      hred_win := hred_win
      hred_all := hred_all
      hlov_win := hlov_win }
  obtain ⟨p1, rp1, hpcp1, hregp1, hmemp1, hnz_p1, htail_le_p1, hmin_p1⟩ :=
    run_primal_block_enum peCtx (ret := 2782) (by omega) hpcp0 hx1_p0
      ((hrp0 .x8 (by decide)).trans hinvb1.1)
      ((hrp0 .x9 (by decide)).trans hinvb1.2.1)
      ((hrp0 .x18 (by decide)).trans hinvb1.2.2.1)
      ((hrp0 .x19 (by decide)).trans hinvb1.2.2.2.1)
      ((hrp0 .x21 (by decide)).trans hinvb1.2.2.2.2.1)
      ((hrp0 .x22 (by decide)).trans hinvb1.2.2.2.2.2.1)
      ((hrp0 .x23 (by decide)).trans hinvb1.2.2.2.2.2.2.1)
      ((hrp0 .x24 (by decide)).trans hinvb1.2.2.2.2.2.2.2.1)
      (by rw [show rdW p0 (sb + 264) = rdW b1 (sb + 264) by simp only [rdW, MachineState.getMem, hmp0], h264_b1, h264])
      (by rw [show rdW p0 (sb + 272) = rdW b1 (sb + 272) by simp only [rdW, MachineState.getMem, hmp0], h272_b1, h272])
      (by rw [getS_of_mem_eq hmp0]; exact hinvb1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [getS_of_mem_eq hmp0]; exact hinvb1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [getS_of_mem_eq hmp0]; exact hinvb1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun r col hr hcol => by rw [getS_of_mem_eq hmp0]; exact hMb1 r col hr hcol)
  have hmem_p1_b1 : MemExcept b1 p1 (AepsMod bBase mBase nBase eBase euBuf k L sb tb) :=
    (MemExcept.of_mem_eq hmp0 _).trans (hmemp1.mono fun _ ha => enumMod_to_aepsMod hL30 ha)
  have hBp1 : readB p1 bBase k = readB s bBase k := by
    funext r col; have hle := bAddr_le_end_en (bBase := bBase) r.isLt col.isLt
    change (rdW p1 _).toInt = (rdW s _).toInt
    rw [hmemp1 _ (by have := ctx.hb.lt_pow64; omega) (not_enumMod_of_disj
      (ctx.hb_e.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
      (ctx.hb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))]
    exact congrFun (congrFun hBp0 r) col
  -- Use EuclidBounds.primal_coeff_le_3275_and_sum_le_9821 on best_x in bank 1
  have hcoeff_bnd := HermiteSVP.EuclidBounds.primal_coeff_le_3275_and_sum_le_9821 (readB s bBase k)
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hac hck hd16 (fun r b _ hrc hab hbr => hred_all r b hab hbr hrc) hlov_win
    (fun u => peReadE p1 eBase k L 1 u) htail_le_p1
  have hx_bnd_eu : ∀ t, a ≤ t → t < c → |(rdW p1 (eBase + (k + t) * (8 * L))).toInt| < 2 ^ 62 := by
    intro t h1 h2
    have := hcoeff_bnd.1 t h1 h2
    have hlt62 : (3275 : Int) < 2 ^ 62 := by norm_num
    -- Match single-limb signed value of small coefficient `|x[t]| ≤ 3275`
    have hpe : peReadE p1 eBase k L 1 t = (rdW p1 (eBase + (k + t) * (8 * L))).toInt := by
      have hne : eAddr eBase k L 1 t = eBase + (k + t) * (8 * L) := by simp [eAddr]
      rw [← hne]
      exact (getS_eq_rdW_toInt_of_abs_lt (by omega) (by linarith [this, hlt62] : |peReadE p1 eBase k L 1 t| < 2 ^ 63))
    rw [← hpe]; linarith
  have hsum_eu : (∑ t ∈ Finset.Ico a c, (rdW p1 (eBase + (k + t) * (8 * L))).toInt.natAbs) ≤ 9821 := by
    have hsum_eq : ∑ t ∈ Finset.Ico a c, (rdW p1 (eBase + (k + t) * (8 * L))).toInt.natAbs =
        ∑ t ∈ Finset.Ico a c, (peReadE p1 eBase k L 1 t).natAbs :=
      Finset.sum_congr rfl fun t ht => by
        have ht' := Finset.mem_Ico.mp ht
        have h1 := hcoeff_bnd.1 t ht'.1 ht'.2
        unfold peReadE at h1
        have hne : eAddr eBase k L 1 t = eBase + (k + t) * (8 * L) := by simp [eAddr]
        have hpe : peReadE p1 eBase k L 1 t = (rdW p1 (eBase + (k + t) * (8 * L))).toInt := by
          rw [← hne]; exact getS_eq_rdW_toInt_of_abs_lt (by omega) (by linarith)
        rw [hpe]
    rw [hsum_eq]
    have h2 := hcoeff_bnd.2
    exact_mod_cast (by simpa [Int.natCast_natAbs] using h2 : ((∑ t ∈ Finset.Ico a c, (peReadE p1 eBase k L 1 t).natAbs : Nat) : Int) ≤ 9821)
  -- 3. 2782: JAL primal_euclid_insert → 2783
  obtain ⟨e0, re0, hpce0, hme0, hx1_e0, hre0⟩ :=
    step_jal_ex (regions := regions) (s := p1) (idx := 2782) (target := lbl_primal_euclid_insert)
      (by omega) hpcp1 dec_2782 (pc_jal_bwd (off := 2093276) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have hBe0 : readB e0 bBase k = readB s bBase k := (readB_of_mem_eq hme0).trans hBp1
  have hcs_p1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → p1.getReg r = s.getReg r := fun r hr h1 =>
    (hregp1 r hr h1).trans ((hrp0 r h1).trans (hregb1 r hr h1))
  have hhdr_keep : ∀ off, (off = 264 ∨ off = 272 ∨ off = 280 ∨ off = 288 ∨ off = 296 ∨ off = 368) →
      rdW e0 (sb + off) = rdW s (sb + off) := fun off hoff => by
    have hnot_enum : ¬EnumMod eBase k L sb tb (sb + off) :=
      not_enumMod_of_hdr_off ctx.he_hdr ctx.htb_hdr hoff
    rw [show rdW e0 (sb + off) = rdW p1 (sb + off) by simp only [rdW, MachineState.getMem, hme0],
        hmemp1 (sb + off) (by rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega) hnot_enum,
        show rdW p0 (sb + off) = rdW b1 (sb + off) by simp only [rdW, MachineState.getMem, hmp0]]
    rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h264_b1
    · exact h272_b1
    · exact hinvb1.2.2.2.2.2.2.2.2.2.2.2.1.trans hinv.2.2.2.2.2.2.2.2.2.2.2.1.symm
    · exact h288_b1
    · exact h296_b1
    · exact hinvb1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  obtain ⟨eu1, g_eu, U_eu, reu1, hpceu1, hU_uni, hBeu1, hrow_a_eu, hgcd_eu, hBeu1_bnd, hmemeu1, hregeu1, hchain_eu, hcol_eu⟩ :=
    run_primal_euclid_insert (retIdx := 2783) (stride := 8 * L) (M_B := M_B) (S_x := 9821)
      (by omega) hac hck (by omega) ctx.hb (by have := ctx.hb.word (by nlinarith : 0 < k * k); exact by simpa using this.2.1)
      ctx.heu (by have := ctx.heu.word (by omega : 0 < k); exact by simpa using this.2.1)
      (fun i hi => by
        have hw := (ctx.he.toRead).word (by nlinarith : (k + i) * L < (5 * k + 1) * L)
        have haddr : eBase + (k + i) * (8 * L) = eBase + 8 * ((k + i) * L) := by ring
        rw [haddr]; exact hw)
      (fun i hi => ctx.heu_e.elim (fun h => Or.inr (by nlinarith)) (fun h => Or.inl (by nlinarith)))
      (fun i hi => ctx.he_hdr.elim (fun h => by nlinarith) (fun h => by nlinarith))
      (by have hw := ctx.hhdr.slot (off := 33) (by decide); exact ⟨hw.1, hw.2.1, hw.2.2.2⟩)
      (by have hw := ctx.hhdr.slot (off := 34) (by decide); exact ⟨hw.1, hw.2.1, hw.2.2.2⟩)
      (by have hw := ctx.hhdr.slot (off := 38) (by decide); exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩)
      (by have hw := ctx.hhdr.slot (off := 41) (by decide); exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩)
      (by have hw := ctx.hhdr.slot (off := 46) (by decide); exact ⟨hw.1, hw.2.1, hw.2.2.2⟩)
      (ctx.hb_eu.elim (fun h => Or.inr (by nlinarith)) (fun h => Or.inl h))
      (fun off ho => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl|rfl|rfl|rfl|rfl <;> (rcases ctx.hb_hdr with h|h <;> [exact Or.inr (by nlinarith); exact Or.inl (by nlinarith)]))
      (fun off ho => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl|rfl|rfl|rfl|rfl <;> (rcases ctx.heu_hdr with h|h <;> [exact Or.inr (by omega); exact Or.inl (by omega)]))
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      (by decide) hΦ_lt e0 hpce0 hx1_e0
      ((hre0 .x8 (by decide)).trans ((hcs_p1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1))
      ((hre0 .x18 (by decide)).trans ((hcs_p1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1))
      ((hre0 .x19 (by decide)).trans ((hcs_p1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1))
      ((hre0 .x21 (by decide)).trans ((hcs_p1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1))
      ((hre0 .x23 (by decide)).trans ((hcs_p1 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1))
      ((hre0 .x27 (by decide)).trans ((hcs_p1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1))
      ((hhdr_keep 264 (Or.inl rfl)).trans h264)
      ((hhdr_keep 272 (Or.inr (Or.inl rfl))).trans h272)
      ((hhdr_keep 368 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by simpa [rdW, MachineState.getMem, hme0] using hx_bnd_eu)
      (by simpa [rdW, MachineState.getMem, hme0] using hsum_eu)
      (by rw [hBe0]; exact hB_bnd)
  have hdet_eu1 : (Matrix.of (readB eu1 bBase k)).det ≠ 0 := by
    rw [hBeu1, hBe0]
    exact det_rowTr_ne (readB s bBase k) hU_uni hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hx_eq_e0 : ∀ t, a ≤ t → t < c →
      (rdW e0 (eBase + (k + t) * (8 * L))).toInt = peReadE p1 eBase k L 1 t := by
    intro t ht1 ht2
    have h1 := hcoeff_bnd.1 t ht1 ht2
    unfold peReadE at h1
    have hne : eAddr eBase k L 1 t = eBase + (k + t) * (8 * L) := by simp [eAddr]
    have hpe : peReadE p1 eBase k L 1 t = (rdW p1 (eBase + (k + t) * (8 * L))).toInt := by
      unfold peReadE; rw [← hne]
      exact getS_eq_rdW_toInt_of_abs_lt (by omega) (by linarith)
    rw [hpe]; simp [rdW, MachineState.getMem, hme0]
  have hg_ne : g_eu.toInt ≠ 0 := by
    obtain ⟨u0, hu0_a, hu0_c, hu0_ne⟩ := hnz_p1
    intro hg0
    have hgcd0 : ((Finset.Ico a c).gcd fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt.natAbs) = 0 := by
      rw [← hgcd_eu, hg0]; rfl
    have hu0_zero : (rdW e0 (eBase + (k + u0) * (8 * L))).toInt.natAbs = 0 := by
      have hdvd := Finset.gcd_dvd (Finset.mem_Ico.mpr ⟨hu0_a, hu0_c⟩)
        (f := fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt.natAbs)
      rw [hgcd0, zero_dvd_iff] at hdvd
      exact hdvd
    rw [hx_eq_e0 u0 hu0_a hu0_c, Int.natAbs_eq_zero] at hu0_zero
    exact hu0_ne hu0_zero
  have hpr_tail_le : primalSqNormQ (readB s bBase k) a c (fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt) ≤
      gsSqQ (readB s bBase k) a (by omega) := by
    rw [← primalBlockTail_eq_primalSqNormQ (readB s bBase k) hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hck]
    have hcongr : primalBlockTail (readB s bBase k) c
        (fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt) a =
        primalBlockTail (readB s bBase k) c (fun t => peReadE p1 eBase k L 1 t) a := by
      unfold primalBlockTail
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_Ico.mp ht
      split_ifs with htk
      · congr 1; congr 1
        dsimp only
        rw [hx_eq_e0 t ht'.1 ht'.2]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := Finset.mem_Ico.mp hu
        split_ifs with huk
        · rw [hx_eq_e0 u (by omega) hu'.2]
        · rfl
      · rfl
    rw [hcongr]
    exact htail_le_p1
  have ⟨hgs_eu1, hbd_eu1, hrows_eu1⟩ := heu_fit (readB eu1 bBase k) hBeu1_bnd
    (fun r hr col => by
      rw [hBeu1, hBe0]
      rcases hr with hlt | hge
      · exact rowTr_eq_of_lt_a (readB s bBase k) hU_uni r.val hlt col
      · exact rowTr_eq_of_ge_c (readB s bBase k) hU_uni r.val hge col)
    hdet_eu1
    ⟨fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt, by rwa [hBe0] at hchain_eu, hpr_tail_le⟩
  have hcs_eu1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → eu1.getReg r = s.getReg r := fun r hr h1 =>
    (hregeu1 r hr h1).trans ((hre0 r h1).trans (hcs_p1 r hr h1))
  have hmem_eu1_p1 : MemExcept p1 eu1 (AepsMod bBase mBase nBase eBase euBuf k L sb tb) :=
    (MemExcept.of_mem_eq hme0 _).trans (hmemeu1.mono fun addr ha => by
      rcases ha with h|h|h|h
      · exact Or.inl ⟨h.1, by have : bBase + 8 * k * k = bBase + 8 * (k * k) := (by ring); omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))))))
  have hinv_eu1 : AepsInv ctx eu1 :=
    ⟨(hcs_eu1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1,
     (hcs_eu1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1,
     (hcs_eu1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1,
     (hcs_eu1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1,
     (hcs_eu1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1,
     (hcs_eu1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1,
     (hcs_eu1 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1,
     (hcs_eu1 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1,
     (hcs_eu1 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1,
     (hcs_eu1 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1,
     (hcs_eu1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
     (hmemeu1 (sb + 280) (by omega) (not_euclidMod_of_hdr_off ctx.hb_hdr ctx.heu_hdr (Or.inr (Or.inr (Or.inl rfl))))).trans ((hhdr_keep 280 (Or.inr (Or.inr (Or.inl rfl)))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.1),
     (hmemeu1 (sb + 368) (by omega) (not_euclidMod_of_hdr_off ctx.hb_hdr ctx.heu_hdr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))).trans ((hhdr_keep 368 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.1),
     (getS_congr fun l hl => hmem_eu1_p1 _ (by omega) (not_aepsMod_tb_zero_one ctx ⟨by omega, by omega⟩)).trans
       ((getS_congr fun l hl => hmem_p1_b1 _ (by omega) (not_aepsMod_tb_zero_one ctx ⟨by omega, by omega⟩)).trans hinvb1.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
     (getS_congr fun l hl => hmem_eu1_p1 _ (by omega) (not_aepsMod_tb_zero_one ctx ⟨by omega, by omega⟩)).trans
       ((getS_congr fun l hl => hmem_p1_b1 _ (by omega) (not_aepsMod_tb_zero_one ctx ⟨by omega, by omega⟩)).trans hinvb1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
     (getS_congr fun l hl => hmem_eu1_p1 _ (by omega) (not_aepsMod_tb_zero_one ctx ⟨by omega, by omega⟩)).trans
       ((getS_congr fun l hl => hmem_p1_b1 _ (by omega) (not_aepsMod_tb_zero_one ctx ⟨by omega, by omega⟩)).trans hinvb1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
     fun off ho => (hmem_eu1_p1 (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega) (fun hmod => by have := ctx.hdata_disj _ hmod; omega)).trans ((hmem_p1_b1 (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega) (fun hmod => by have := ctx.hdata_disj _ hmod; omega)).trans (hinvb1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho)),
     hdet_eu1, hgs_eu1, ⟨hbd_eu1, hrows_eu1⟩⟩
  -- 4. 2783: JAL bareiss_gs → 2784
  have hbnds1 := aeps_bareiss_bounds (readB eu1 bBase k) hL30 hk33 hdet_eu1 hbd_eu1 hrows_eu1
  obtain ⟨b2, rb2, hpcb2, hregb2, hmemb2, hinvb2, hBb2, h264_b2, h272_b2, h288_b2, h296_b2, hMb2⟩ :=
    aeps_call_bareiss ctx (callIdx := 2783) (retIdx := 2784) (by decide) (by omega) rfl dec_2783 hpceu1
      (pc_jal_bwd (off := 2089112) (by decide) (by decide) (by omega) (by decide)) hinv_eu1 hbnds1.1 hbnds1.2
  -- 5. 2784..2785: LD x5 x21 264; SD x21 x5 384 (H_SR_I := a)
  have h264r := ctx.hhdr.slot (off := 33) (by decide)
  have h384w := ctx.hhdr.slot (off := 48) (by decide)
  obtain ⟨s_ld, r_ld, hpc_ld, hm_ld, hx5_ld, hr_ld⟩ := step_ld_ex (regions := regions) (s := b2) (idx := 2784) (addr := sb + 264) (by omega) hpcb2 dec_2784
    (by rw [hinvb2.2.2.2.2.1, show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264r.1 h264r.2.1 h264r.2.2.2 (by decide)
  obtain ⟨s_sd, r_sd, hpc_sd, hwr_sd, hfr_sd, hr_sd⟩ := step_sd_ex (regions := regions) (s := s_ld) (idx := 2785) (addr := sb + 384) (by omega) hpc_ld dec_2785
    (by rw [(hr_ld .x21 (by decide)).trans hinvb2.2.2.2.2.1, show (384 : BitVec 12) = BitVec.ofNat 12 384 from rfl, bv64_add_sext12_nat (off := 384) (by decide)]) h384w.1 h384w.2.1 h384w.2.2.1
  -- 6. 2786: JAL x1 lbl_sr_row (1002), ret 2787
  obtain ⟨s_sr0, r_sr0, hpc_sr0, hm_sr0, hx1_sr0, hr_sr0⟩ :=
    step_jal_ex (regions := regions) (s := s_sd) (idx := 2786) (target := lbl_sr_row)
      (by omega) hpc_sd dec_2786 (pc_jal_bwd (off := 2090016) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have hB_sr0 : readB s_sr0 bBase k = readB eu1 bBase k := by
    funext r col; have hle := bAddr_le_end_en (bBase := bBase) r.isLt col.isLt
    change (rdW s_sr0 (bAddr bBase k r.val col.val)).toInt = (rdW eu1 (bAddr bBase k r.val col.val)).toInt
    rw [show rdW s_sr0 (bAddr bBase k r.val col.val) = rdW s_sd (bAddr bBase k r.val col.val) by simp only [rdW, MachineState.getMem, hm_sr0],
        hfr_sd (bAddr bBase k r.val col.val) (by have := ctx.hb.lt_pow64; omega) (by rcases ctx.hb_hdr with h|h <;> omega),
        show rdW s_ld (bAddr bBase k r.val col.val) = rdW b2 (bAddr bBase k r.val col.val) by simp only [rdW, MachineState.getMem, hm_ld]]
    exact congrFun (congrFun hBb2 r) col
  have hpre_eu1 := hred_pre (readB eu1 bBase k)
    (fun r hr col => by rw [hBeu1, hBe0]; exact rowTr_eq_of_lt_a (readB s bBase k) hU_uni r hr col)
    ⟨g_eu.toInt, fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt, hg_ne,
      fun col => by simpa [hBe0] using hrow_a_eu col, hpr_tail_le⟩
  obtain ⟨s_sr, r_sr, hpc_sr, hreg_sr, hmem_sr, htone_sr, hfix_sr, hsame_sr, _, hdet_sr, hgs_sr, _, hred_sr, _, hbD_sr, hrows_sr, _, hunim_sr⟩ :=
    run_sr_row (regions := regions) (s := s_sr0) (i := a) (ret := 2787) (B0 := readB s bBase k)
      ctx.hb ctx.hm
      (by simpa using aeps_tb_slot ctx.htb 0 2 (by decide)) (aeps_tb_slot ctx.htb 2 2 (by decide))
      (aeps_tb_slot ctx.htb 4 2 (by decide)) (aeps_tb_slot ctx.htb 6 3 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 9 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 10 1 (by decide))
      (aeps_tb_slot ctx.htb 11 2 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 13 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 14 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 15 1 (by decide))
      ctx.h_tone
      (by simpa using aeps_tb_slot ctx.htb 31 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 32 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 33 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 34 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 40 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 42 1 (by decide))
      (aeps_tb_slot ctx.htb 43 2 (by decide))
      ctx.hhdr.toHdrOk
      (ctx.hhdr.sub (off := 47) (n := 1) (by decide))
      ((ctx.hhdr.sub (off := 48) (n := 1) (by decide)).toRead)
      hL30 (by omega) hk33 (by omega)
      (ctx.hb_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
      ctx.hb_hdr ctx.hb_m
      (ctx.hm_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
      ctx.hm_hdr
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr h))
      hpc_sr0 hx1_sr0
      ((hr_sr0 .x8 (by decide)).trans ((hr_sd .x8).trans ((hr_ld .x8 (by decide)).trans hinvb2.1)))
      ((hr_sr0 .x9 (by decide)).trans ((hr_sd .x9).trans ((hr_ld .x9 (by decide)).trans hinvb2.2.1)))
      ((hr_sr0 .x18 (by decide)).trans ((hr_sd .x18).trans ((hr_ld .x18 (by decide)).trans hinvb2.2.2.1)))
      ((hr_sr0 .x19 (by decide)).trans ((hr_sd .x19).trans ((hr_ld .x19 (by decide)).trans hinvb2.2.2.2.1)))
      ((hr_sr0 .x21 (by decide)).trans ((hr_sd .x21).trans ((hr_ld .x21 (by decide)).trans hinvb2.2.2.2.2.1)))
      ((hr_sr0 .x22 (by decide)).trans ((hr_sd .x22).trans ((hr_ld .x22 (by decide)).trans hinvb2.2.2.2.2.2.1)))
      ((hr_sr0 .x24 (by decide)).trans ((hr_sd .x24).trans ((hr_ld .x24 (by decide)).trans hinvb2.2.2.2.2.2.2.2.1)))
      ((hr_sr0 .x27 (by decide)).trans ((hr_sd .x27).trans ((hr_ld .x27 (by decide)).trans hinvb2.2.2.2.2.2.2.2.2.2.2.1)))
      (by rw [show rdW s_sr0 (sb + 384) = rdW s_sd (sb + 384) by simp only [rdW, MachineState.getMem, hm_sr0],
              hwr_sd, hx5_ld, h264_b2,
              hmemeu1 (sb + 264) (by omega) (not_euclidMod_of_hdr_off ctx.hb_hdr ctx.heu_hdr (Or.inl rfl)),
              hhdr_keep 264 (Or.inl rfl), h264])
      (by rw [getS_congr (s := b2) (s' := s_sr0) fun l hl => by
            rw [show rdW s_sr0 (tb + 30 * (8 * L) + 8 * l) = rdW s_sd (tb + 30 * (8 * L) + 8 * l) by simp only [rdW, MachineState.getMem, hm_sr0],
                hfr_sd _ (by omega) (by rcases ctx.htb_hdr with h|h <;> omega)]
            simp only [rdW, MachineState.getMem, hm_ld]]
          exact hinvb2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hB_sr0, hBeu1, hBe0]; exact sameRowLat_of_unimodular _ hU_uni)
      (by have hsq : U_eu.det ^ 2 = 1 := by
            rcases (abs_eq (by norm_num : (0 : Int) ≤ 1)).mp hU_uni.det_abs_one with h | h <;> rw [h] <;> norm_num
          rw [hB_sr0, hBeu1, hBe0, ofRowTr, Matrix.det_mul, Matrix.det_transpose, mul_pow, hsq, one_mul])
      (by rw [hB_sr0]; exact hdet_eu1)
      (by rw [hB_sr0]; exact hgs_eu1)
      (by rw [hB_sr0]; exact hbd_eu1)
      (by rw [hB_sr0]; exact hpre_eu1.1)
      (by rw [hB_sr0]; exact hpre_eu1.2)
      (by rw [hB_sr0]; exact hrows_eu1)
      (fun r col hr hcol => by
        rw [getS_congr (s := b2) (s' := s_sr0) fun l hl => by
              have hle := triAddr_le_end (mBase := mBase) (L := L) hr hcol
              have hge := triAddr_ge mBase L r col
              have hmul_m : 8 * (k * (k + 1) / 2 * L) = k * (k + 1) / 2 * (8 * L) := by ring
              rw [show rdW s_sr0 (triAddr mBase L r col + 8 * l) = rdW s_sd (triAddr mBase L r col + 8 * l) by simp only [rdW, MachineState.getMem, hm_sr0],
                  hfr_sd _ (by have := ctx.hm.lt_pow64; omega) (by rcases ctx.hm_hdr with h|h <;> omega)]
              simp only [rdW, MachineState.getMem, hm_ld],
            hB_sr0]
        exact hMb2 r col hr hcol)
  -- 7. 2787: JAL x0 lbl_aeps_lp (2756)
  obtain ⟨sf, r_j, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (s := s_sr) (idx := 2787) (target := lbl_aeps_lp)
      (by omega) hpc_sr dec_2787 (pc_jal_bwd (off := 2097028) (by decide) (by decide) (by omega) (by decide))
  have hm_sf_sr : sf.mem = s_sr.mem := hmf
  have hB_sf_sr : readB sf bBase k = readB s_sr bBase k := readB_of_mem_eq hm_sf_sr
  have hmem_sr_b2 : MemExcept b2 s_sr (AepsMod bBase mBase nBase eBase euBuf k L sb tb) :=
    (MemExcept.of_mem_eq hm_ld _).trans
      ((show MemExcept s_ld s_sd (AepsMod bBase mBase nBase eBase euBuf k L sb tb) from
        fun a ha hn => hfr_sd a ha (fun heq => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))))).trans
      ((MemExcept.of_mem_eq hm_sr0 _).trans (hmem_sr.mono fun a ha => by
        rcases ha with hsr | h376
        · rcases hsr with h|h|h|h|h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange] at h ⊢; omega, by simp only [InRange] at h ⊢; omega⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange] at h ⊢; omega, by simp only [InRange] at h ⊢; omega⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange] at h ⊢; omega, by simp only [InRange] at h ⊢; omega⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange] at h ⊢; omega, by simp only [InRange] at h ⊢; omega⟩)))))
          · have hsb := srRowHdr_in_sb h
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by simp only [InRange] at hsb; omega, by simp only [InRange] at hsb; omega⟩, by simp only [InRange] at hsb; omega⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))))))))
  have hmem_s_sf : MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) :=
    hmemb1.trans (hmem_p1_b1.trans (hmem_eu1_p1.trans (hmemb2.trans (hmem_sr_b2.trans (MemExcept.of_mem_eq hm_sf_sr _)))))
  have hcs : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r := fun r hr h1 =>
    (hrf r).trans ((hreg_sr r hr).trans ((hr_sr0 r h1).trans ((hr_sd r).trans
      ((hr_ld r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans
        ((hregb2 r hr h1).trans (hcs_eu1 r hr h1))))))
  have hkeep_hdr : ∀ off, (off = 280 ∨ off = 288 ∨ off = 296 ∨ off = 368) →
      rdW sf (sb + off) = rdW s (sb + off) := fun off hoff => by
    have hoff6 : off = 264 ∨ off = 272 ∨ off = 280 ∨ off = 288 ∨ off = 296 ∨ off = 368 := by
      rcases hoff with rfl|rfl|rfl|rfl <;> simp
    rw [show rdW sf (sb + off) = rdW s_sr (sb + off) by simp only [rdW, MachineState.getMem, hm_sf_sr],
        hmem_sr (sb + off) (by rcases hoff with rfl|rfl|rfl|rfl <;> omega) (by
          rintro (hsr | h376)
          · rcases hsr with h|h|h|h|h|h|h
            · rcases hoff with rfl|rfl|rfl|rfl <;> rcases ctx.hb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega
            · rcases hoff with rfl|rfl|rfl|rfl <;> rcases ctx.hm_hdr with h1|h1 <;> simp only [InRange] at h <;> omega
            · rcases hoff with rfl|rfl|rfl|rfl <;> rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega
            · rcases hoff with rfl|rfl|rfl|rfl <;> rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega
            · rcases hoff with rfl|rfl|rfl|rfl <;> rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega
            · rcases hoff with rfl|rfl|rfl|rfl <;> rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega
            · have hsb := srRowHdr_in_sb h; simp only [InRange] at hsb; rcases hoff with rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl <;> omega),
        show rdW s_sr0 (sb + off) = rdW s_sd (sb + off) by simp only [rdW, MachineState.getMem, hm_sr0],
        hfr_sd (sb + off) (by rcases hoff with rfl|rfl|rfl|rfl <;> omega) (by rcases hoff with rfl|rfl|rfl|rfl <;> omega),
        show rdW s_ld (sb + off) = rdW b2 (sb + off) by simp only [rdW, MachineState.getMem, hm_ld]]
    rcases hoff with rfl|rfl|rfl|rfl
    · exact hinvb2.2.2.2.2.2.2.2.2.2.2.2.1.trans hinv.2.2.2.2.2.2.2.2.2.2.2.1.symm
    · exact h288_b2.trans ((hmemeu1 (sb + 288) (by omega) (not_euclidMod_of_hdr_off ctx.hb_hdr ctx.heu_hdr hoff6)).trans (hhdr_keep 288 hoff6))
    · exact h296_b2.trans ((hmemeu1 (sb + 296) (by omega) (not_euclidMod_of_hdr_off ctx.hb_hdr ctx.heu_hdr hoff6)).trans (hhdr_keep 296 hoff6))
    · exact hinvb2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  have hpr_spec_eu1 : OpSpec k hermiteR (.primalSvp a c)
      (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB eu1 bBase k))ᵀ := by
    have hB_eu_s : readB eu1 bBase k = rowTr (readB s bBase k) U_eu := by
      rw [hBeu1, hBe0]
    refine opSpec_primal_of_pe_euclid hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hac hck hd16
      hU_uni hB_eu_s hg_ne (fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt)
      (fun col => by simpa [hBe0] using hrow_a_eu col)
      (fun y hy => by
        have hcongr : primalBlockTail (readB s bBase k) c
            (fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt) a =
            primalBlockTail (readB s bBase k) c (fun t => peReadE p1 eBase k L 1 t) a := by
          unfold primalBlockTail
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht' := Finset.mem_Ico.mp ht
          split_ifs with htk
          · congr 1; congr 1
            dsimp only
            rw [hx_eq_e0 t ht'.1 ht'.2]
            congr 1
            refine Finset.sum_congr rfl fun u hu => ?_
            have hu' := Finset.mem_Ico.mp hu
            split_ifs with huk
            · rw [hx_eq_e0 u (by omega) hu'.2]
            · rfl
          · rfl
        rw [hcongr]
        exact hmin_p1 y hy)
  have hpr_spec_sf : OpSpec k hermiteR (.primalSvp a c)
      (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ := by
    obtain ⟨_, _, _, hunim_eu, hwd_eu⟩ := hpr_spec_eu1
    have hunim_sr_ac : UnimodularOnWindow (Matrix.of (readB eu1 bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ a c := by
      rw [hB_sf_sr, ← hB_sr0]
      exact hunim_sr a c le_rfl hac hck
    have hfr_eu : FullRank (Matrix.of (readB eu1 bBase k))ᵀ := by
      unfold FullRank
      rw [Matrix.transpose_transpose, Matrix.det_mul, Matrix.det_transpose]
      exact mul_self_pos.mpr hdet_eu1
    have hfr_sf : FullRank (Matrix.of (readB sf bBase k))ᵀ := by
      unfold FullRank
      rw [Matrix.transpose_transpose, Matrix.det_mul, Matrix.det_transpose, hB_sf_sr]
      exact mul_self_pos.mpr hdet_sr
    have hgs_eq : gsSqQ (readB sf bBase k) a (by omega) = gsSqQ (readB eu1 bBase k) a (by omega) := by
      rw [gsSqQ_eq_bD_div (readB sf bBase k) (by rw [hB_sf_sr]; exact hdet_sr) (by omega),
          gsSqQ_eq_bD_div (readB eu1 bBase k) hdet_eu1 (by omega),
          hB_sf_sr, hbD_sr (a + 1) (by omega), hbD_sr a (by omega), hB_sr0]
    have hwd_eq : windowDet (Matrix.of (readB sf bBase k))ᵀ a (a + 1) (by omega) (by omega) =
        windowDet (Matrix.of (readB eu1 bBase k))ᵀ a (a + 1) (by omega) (by omega) := by
      have hsq1 : windowDet (Matrix.of (readB sf bBase k))ᵀ a (a + 1) (by omega) (by omega) ^ 2 =
          (gsSqQ (readB sf bBase k) a (by omega) : ℝ) := by
        rw [windowDet_sq_eq_prod_gsNormSq _ hfr_sf (by omega) (by omega)]
        have hico : Finset.Ico a (a + 1) = {a} := by ext t; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hico, Finset.prod_singleton, dif_pos (by omega)]
        exact congrArg ((↑) : ℚ → ℝ) (gsNormSq_transpose_eq (readB sf bBase k) (by rw [hB_sf_sr]; exact hdet_sr) ⟨a, by omega⟩)
      have hsq2 : windowDet (Matrix.of (readB eu1 bBase k))ᵀ a (a + 1) (by omega) (by omega) ^ 2 =
          (gsSqQ (readB eu1 bBase k) a (by omega) : ℝ) := by
        rw [windowDet_sq_eq_prod_gsNormSq _ hfr_eu (by omega) (by omega)]
        have hico : Finset.Ico a (a + 1) = {a} := by ext t; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hico, Finset.prod_singleton, dif_pos (by omega)]
        exact congrArg ((↑) : ℚ → ℝ) (gsNormSq_transpose_eq (readB eu1 bBase k) hdet_eu1 ⟨a, by omega⟩)
      have hsq_eq : windowDet (Matrix.of (readB sf bBase k))ᵀ a (a + 1) (by omega) (by omega) ^ 2 =
          windowDet (Matrix.of (readB eu1 bBase k))ᵀ a (a + 1) (by omega) (by omega) ^ 2 := by
        rw [hsq1, hsq2, hgs_eq]
      exact (sq_eq_sq₀ (windowDet_nonneg (Matrix.of (readB sf bBase k))ᵀ a (a + 1) (by omega) (by omega))
        (windowDet_nonneg (Matrix.of (readB eu1 bBase k))ᵀ a (a + 1) (by omega) (by omega))).mp hsq_eq
    exact opSpec_primal_of_windowDet hac hck (hunim_eu.trans hunim_sr_ac) (hwd_eq ▸ hwd_eu)
  have r_pr_all := ((((((rb1.thenDo (GuardedRunsLe.of_exact rp0)).thenDo rp1).thenDo (GuardedRunsLe.of_exact re0)).thenDo reu1).thenDo rb2).thenDo ((GuardedRunsLe.of_exact (r_ld.thenDo r_sd)).thenDo ((GuardedRunsLe.of_exact r_sr0).thenDo r_sr))).thenDo (GuardedRunsLe.of_exact r_j)
  have hbar_eq : cBareissExact k L = cBlllBareiss k L := rfl
  refine ⟨sf, r_pr_all.mono (by simp only [hbar_eq]; omega) (by simp only [hbar_eq, instructionCycles]; omega),
    hpcf, hcs, hmem_s_sf,
    ⟨(hcs .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1,
     (hcs .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1,
     (hcs .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1,
     (hcs .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1,
     (hcs .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1,
     (hcs .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1,
     (hcs .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1,
     (hcs .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1,
     (hcs .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1,
     (hcs .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1,
     (hcs .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
     (hkeep_hdr 280 (Or.inl rfl)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.1,
     (hkeep_hdr 368 (Or.inr (Or.inr (Or.inr rfl)))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_congr fun l hl => hmem_s_sf _ (by omega) (not_aepsMod_tb_zero_one ctx ⟨by omega, by omega⟩)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_congr fun l hl => hmem_s_sf _ (by omega) (not_aepsMod_tb_zero_one ctx ⟨by omega, by omega⟩)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_of_mem_eq hm_sf_sr).trans htone_sr,
     fun off ho => (hmem_s_sf (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega)
       (fun hmod => by have := ctx.hdata_disj _ hmod; omega)).trans (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho),
     by rw [hB_sf_sr]; exact hdet_sr,
     by rw [hB_sf_sr]; exact hgs_sr,
     ⟨by rw [hB_sf_sr]; exact hbd_eu1.of_bD_le (fun m hm => by rw [hbD_sr m hm, hB_sr0]),
      by rw [hB_sf_sr]; exact hrows_sr⟩⟩,
    hkeep_hdr 288 (Or.inr (Or.inl rfl)),
    hkeep_hdr 296 (Or.inr (Or.inr (Or.inl rfl))),
    by rw [hB_sf_sr]; exact hsame_sr,
    hpr_spec_sf,
    by rw [hB_sf_sr]; exact hred_sr,
    fun r hr col => by
      rw [hB_sf_sr, hfix_sr r (by omega) col, hB_sr0, hBeu1, hBe0]
      rcases hr with hlt | hge
      · exact rowTr_eq_of_lt_a (readB s bBase k) hU_uni r.val hlt col
      · exact rowTr_eq_of_ge_c (readB s bBase k) hU_uni r.val hge col,
    ⟨readB eu1 bBase k, fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt,
      fun r hr col => by rw [hB_sf_sr, hfix_sr r hr col, hB_sr0],
      fun m hm => by rw [hB_sf_sr, hbD_sr m hm, hB_sr0],
      by rwa [hBe0] at hchain_eu,
      by rwa [hBe0] at hcol_eu,
      hpr_tail_le,
      fun y hy => by
        have hcongr : primalBlockTail (readB s bBase k) c
            (fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt) a =
            primalBlockTail (readB s bBase k) c (fun t => peReadE p1 eBase k L 1 t) a := by
          unfold primalBlockTail
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht' := Finset.mem_Ico.mp ht
          split_ifs with htk
          · congr 1; congr 1
            dsimp only
            rw [hx_eq_e0 t ht'.1 ht'.2]
            congr 1
            refine Finset.sum_congr rfl fun u hu => ?_
            have hu' := Finset.mem_Ico.mp hu
            split_ifs with huk
            · rw [hx_eq_e0 u (by omega) hu'.2]
            · rfl
          · rfl
        rw [primalBlockTail_eq_primalSqNormQ _ hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hck,
            primalBlockTail_eq_primalSqNormQ _ hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hck] at hcongr
        have hmin' := hmin_p1 y hy
        rw [primalBlockTail_eq_primalSqNormQ _ hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hck,
            primalBlockTail_eq_primalSqNormQ _ hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hck] at hmin'
        rw [hcongr]; exact hmin',
      ⟨g_eu.toInt, hg_ne, fun col => by simpa [hBe0] using hrow_a_eu col⟩⟩⟩

set_option maxHeartbeats 400000 in
/-- Concrete small-dimension path (`2730..2744`, `2 ≤ k ≤ 28`):
`block_lll(0, k)` → `bareiss_gs` → `primal_block_enum(0, min k 16)` →
`primal_euclid_insert(0, min k 16)` → `JAL lbl_aeps_ret (2788)`. -/
theorem aeps_small_path {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase ret : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hlt29 : k < 29)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2730))
    (hinv : AepsInv ctx s)
    (h256 : rdW s (sb + 256) = BitVec.ofNat 64 (4096 + 4 * ret))
    (hrows_start : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 65) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cAepsSmall k L) (cAepsSmall k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_ret) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
      AepsInv ctx sf ∧
      rdW sf (sb + 256) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      ExecOps k hermiteR (compile false 0 k (treeSmall k))
        (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ := by
  have hk2 := ctx.hk2; have hk33 := ctx.hk33; have hL30 := ctx.hL30
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 48 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; nlinarith
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; nlinarith
  let c := min k 16
  have hc_pos : 0 < c := by omega
  have hc_le_k : c ≤ k := Nat.min_le_left k 16
  have hc_le_16 : c ≤ 16 := Nat.min_le_right k 16
  have h264w := ctx.hhdr.slot (off := 33) (by decide)
  have h272w := ctx.hhdr.slot (off := 34) (by decide)
  -- 2730..2731: SLTI x5 x8 29 (=1); BEQ x5 x0 (not taken)
  have hlt29_bv : (BitVec.ofNat 64 k).slt (signExtend12 (29 : BitVec 12)) = true := by
    rw [show signExtend12 (29 : BitVec 12) = BitVec.ofNat 64 29 by decide, bv64_slt_of_lt (by omega) (by omega)]
    exact decide_eq_true hlt29
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_alu_ex (regions := regions) (s := s) (idx := 2730) (rd := .x5) (val := 1#64) (by omega) hpc dec_2730 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hinv.1, hlt29_bv]; rfl) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1) (idx := 2731) (target := 2732) (by omega) hpc1 dec_2731 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [hx5_1, getReg_x0]; simp only [show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte, hpc1]; rfl)
  -- 2732..2733: sb[264] := 0; sb[272] := k
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2) (idx := 2732) (addr := sb + 264) (by omega) hpc2 dec_2732
    (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hinv.2.2.2.2.1), show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264w.1 h264w.2.1 h264w.2.2.1
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3) (idx := 2733) (addr := sb + 272) (by omega) hpc3 dec_2733
    (by rw [(hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hinv.2.2.2.2.1)), show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272w.1 h272w.2.1 h272w.2.2.1
  -- 2734: JAL block_lll(0, k) → 2735
  obtain ⟨l0, rl0, hpcl0, hml0, hx1_l0, hrl0⟩ :=
    step_jal_ex (regions := regions) (s := s4) (idx := 2734) (target := lbl_block_lll)
      (by omega) hpc4 dec_2734 (pc_jal_bwd (off := 2090460) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have hBl0 : readB l0 bBase k = readB s bBase k := by
    funext r col; have hle := bAddr_le_end_en (bBase := bBase) r.isLt col.isLt
    change (rdW l0 (bAddr bBase k r.val col.val)).toInt = (rdW s (bAddr bBase k r.val col.val)).toInt
    rw [show rdW l0 (bAddr bBase k r.val col.val) = rdW s4 (bAddr bBase k r.val col.val) by simp only [rdW, MachineState.getMem, hml0],
        hfr4 (bAddr bBase k r.val col.val) (by have := ctx.hb.lt_pow64; omega) (by rcases ctx.hb_hdr with h|h <;> omega),
        hfr3 (bAddr bBase k r.val col.val) (by have := ctx.hb.lt_pow64; omega) (by rcases ctx.hb_hdr with h|h <;> omega)]
    simp only [rdW, MachineState.getMem, hm2, hm1]
  obtain ⟨l1, rl1, hpcl1, hregl1, hmeml1, htonel1, _, hsamel1, _, hdetl1, hgsl1, hbdl1, hredl1, hlovl1, hgsrat_l1, hrowsl1, hMl1, hunim_l1⟩ :=
    run_block_lll (regions := regions) (s := l0) (ret := 2735) (a := 0) (c := k)
      ctx.hb ctx.hm
      (by simpa using aeps_tb_slot ctx.htb 0 2 (by decide)) (aeps_tb_slot ctx.htb 2 2 (by decide))
      (aeps_tb_slot ctx.htb 4 2 (by decide)) (aeps_tb_slot ctx.htb 6 3 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 9 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 10 1 (by decide))
      (aeps_tb_slot ctx.htb 11 2 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 13 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 14 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 15 1 (by decide))
      ctx.h_tone
      (by simpa using aeps_tb_slot ctx.htb 31 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 32 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 33 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 34 1 (by decide))
      (aeps_tb_slot ctx.htb 36 2 (by decide)) (aeps_tb_slot ctx.htb 38 2 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 40 1 (by decide))
      (by simpa using aeps_tb_slot ctx.htb 42 1 (by decide))
      (aeps_tb_slot ctx.htb 43 2 (by decide))
      ctx.hhdr.toHdrOk
      (ctx.hhdr.sub (off := 33) (n := 1) (by decide) |>.toRead)
      (ctx.hhdr.sub (off := 34) (n := 1) (by decide) |>.toRead)
      (ctx.hhdr.sub (off := 47) (n := 1) (by decide))
      (ctx.hhdr.sub (off := 48) (n := 1) (by decide))
      hL30 (by omega) le_rfl hk33 (by omega)
      (ctx.hb_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
      ctx.hb_hdr ctx.hb_m
      (ctx.hm_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
      ctx.hm_hdr
      (ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr h))
      (by rw [hBl0]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hBl0]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hBl0]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hBl0]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (fun r hr => (Nat.not_lt_zero r hr).elim)
      (by rw [hBl0]; exact aeps_small_hwin_uncond hk33 (readB s bBase k) hrows_start)
      (by rw [getS_congr (s := s) (s' := l0) fun l hl => by
            rw [show rdW l0 (tb + 30 * (8 * L) + 8 * l) = rdW s4 (tb + 30 * (8 * L) + 8 * l) by simp only [rdW, MachineState.getMem, hml0],
                hfr4 _ (by omega) (by rcases ctx.htb_hdr with h|h <;> omega),
                hfr3 _ (by omega) (by rcases ctx.htb_hdr with h|h <;> omega)]
            simp only [rdW, MachineState.getMem, hm2, hm1]]
          exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hpcl0 hx1_l0
      ((hrl0 .x8 (by decide)).trans ((hr4 .x8).trans ((hr3 .x8).trans ((hr2 .x8).trans ((hr1 .x8 (by decide)).trans hinv.1)))))
      ((hrl0 .x9 (by decide)).trans ((hr4 .x9).trans ((hr3 .x9).trans ((hr2 .x9).trans ((hr1 .x9 (by decide)).trans hinv.2.1)))))
      ((hrl0 .x18 (by decide)).trans ((hr4 .x18).trans ((hr3 .x18).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hinv.2.2.1)))))
      ((hrl0 .x19 (by decide)).trans ((hr4 .x19).trans ((hr3 .x19).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hinv.2.2.2.1)))))
      ((hrl0 .x21 (by decide)).trans ((hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hinv.2.2.2.2.1)))))
      ((hrl0 .x22 (by decide)).trans ((hr4 .x22).trans ((hr3 .x22).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hinv.2.2.2.2.2.1)))))
      ((hrl0 .x24 (by decide)).trans ((hr4 .x24).trans ((hr3 .x24).trans ((hr2 .x24).trans ((hr1 .x24 (by decide)).trans hinv.2.2.2.2.2.2.2.1)))))
      ((hrl0 .x25 (by decide)).trans ((hr4 .x25).trans ((hr3 .x25).trans ((hr2 .x25).trans ((hr1 .x25 (by decide)).trans hinv.2.2.2.2.2.2.2.2.1)))))
      ((hrl0 .x26 (by decide)).trans ((hr4 .x26).trans ((hr3 .x26).trans ((hr2 .x26).trans ((hr1 .x26 (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1)))))
      ((hrl0 .x27 (by decide)).trans ((hr4 .x27).trans ((hr3 .x27).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1)))))
      (by rw [show rdW l0 (sb + 264) = rdW s4 (sb + 264) by simp only [rdW, MachineState.getMem, hml0], hfr4 _ (by omega) (by omega), hwr3, getReg_x0])
      (by rw [show rdW l0 (sb + 272) = rdW s4 (sb + 272) by simp only [rdW, MachineState.getMem, hml0], hwr4, (hr3 .x8).trans ((hr2 .x8).trans ((hr1 .x8 (by decide)).trans hinv.1))])
  -- 2735..2740: x5 := min k 16; sb[264] := 0; sb[272] := min k 16
  have hcs_l1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → l1.getReg r = s.getReg r := fun r hr h1 =>
    (hregl1 r hr).trans ((hrl0 r h1).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))))))
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_alu_ex (regions := regions) (s := l1) (idx := 2735) (rd := .x5) (val := BitVec.ofNat 64 k) (by omega) hpcl1 dec_2735 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hcs_l1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1, sext12_zero, BitVec.add_zero]) (by decide)
  have hlt17_bv : (BitVec.ofNat 64 k).slt (signExtend12 (17 : BitVec 12)) = decide (k < 17) := by
    rw [show signExtend12 (17 : BitVec 12) = BitVec.ofNat 64 17 by decide, bv64_slt_of_lt (by omega) (by omega)]
  obtain ⟨m2, rm2, hpcm2, hmm2, hx6_m2, hrm2⟩ := step_alu_ex (regions := regions) (s := m1) (idx := 2736) (rd := .x6) (val := if k < 17 then 1#64 else 0#64) (by omega) hpcm1 dec_2736 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [(hrm1 .x8 (by decide)).trans ((hcs_l1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1), hlt17_bv]; by_cases h17 : k < 17 <;> simp [h17]) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx5_m3, hrm3⟩ :
      ∃ m3, GuardedRunsLe regions m2 m3 2 2 ∧ m3.pc = BitVec.ofNat 64 (4096 + 4 * 2739) ∧ m3.mem = m2.mem ∧
        m3.getReg .x5 = BitVec.ofNat 64 c ∧ (∀ r, r ≠ .x5 → m3.getReg r = m2.getReg r) := by
    by_cases hk17 : k < 17
    · obtain ⟨t, rt, hpct, hmt, hrt⟩ := step_br_ex (regions := regions) (s := m2) (idx := 2737) (target := 2739) (by omega) hpcm2 dec_2737 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx6_m2, ite_eq_left hk17, getReg_x0]; simp only [show (1#64 != 0#64) = true by decide, ↓reduceIte, hpcm2]
            rw [show (8 : BitVec 13) = BitVec.ofNat 13 8 from rfl]
            exact congrArg m2.setPC (pc_branch_fwd (idx := 2737) (target := 2739) (off := 8) (by decide) (by decide)))
      exact ⟨t, (GuardedRunsLe.of_exact rt).mono (by omega) (by omega), hpct, hmt,
        (hrt .x5).trans ((hrm2 .x5 (by decide)).trans (hx5_m1.trans (by simp [c]; congr 1; omega))), fun r _ => hrt r⟩
    · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_br_ex (regions := regions) (s := m2) (idx := 2737) (target := 2738) (by omega) hpcm2 dec_2737 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx6_m2, ite_eq_right hk17, getReg_x0]; simp only [show (0#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte, hpcm2]; rfl)
      obtain ⟨t2, rt2, hpct2, hmt2, hx5_t2, hrt2⟩ := step_alu_ex (regions := regions) (s := t1) (idx := 2738) (rd := .x5) (val := 16#64) (by omega) hpct1 dec_2738 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
        (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
      exact ⟨t2, GuardedRunsLe.of_exact (rt1.thenDo rt2), hpct2, hmt2.trans hmt1,
        hx5_t2.trans (by simp [c]; congr 1; omega), fun r hr => (hrt2 r hr).trans (hrt1 r)⟩
  obtain ⟨m4, rm4, hpcm4, hwr_m4, hfr_m4, hrm4⟩ := step_sd_ex (regions := regions) (s := m3) (idx := 2739) (addr := sb + 264) (by omega) hpcm3 dec_2739
    (by rw [(hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans ((hcs_l1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1))), show (264 : BitVec 12) = BitVec.ofNat 12 264 from rfl, bv64_add_sext12_nat (off := 264) (by decide)]) h264w.1 h264w.2.1 h264w.2.2.1
  obtain ⟨m5, rm5, hpcm5, hwr_m5, hfr_m5, hrm5⟩ := step_sd_ex (regions := regions) (s := m4) (idx := 2740) (addr := sb + 272) (by omega) hpcm4 dec_2740
    (by rw [(hrm4 .x21).trans ((hrm3 .x21 (by decide)).trans ((hrm2 .x21 (by decide)).trans ((hrm1 .x21 (by decide)).trans ((hcs_l1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1)))), show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272w.1 h272w.2.1 h272w.2.2.1
  have hmem_s_m5 : MemExcept s m5 (AepsMod bBase mBase nBase eBase euBuf k L sb tb) := fun a ha hn => by
    have h264_ne : a ≠ sb + 264 := fun h => hn (h ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))))))
    have h272_ne : a ≠ sb + 272 := fun h => hn (h ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))))))
    rw [hfr_m5 a ha h272_ne, hfr_m4 a ha h264_ne,
        show rdW m3 a = rdW l1 a by simp only [rdW, MachineState.getMem, hmm3, hmm2, hmm1],
        hmeml1 a ha (fun h => hn (by
          rcases h with rfl | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
          · exact blockLLLMod_to_aepsMod hL30 h)),
        show rdW l0 a = rdW s4 a by simp only [rdW, MachineState.getMem, hml0],
        hfr4 a ha h272_ne, hfr3 a ha h264_ne]
    simp only [rdW, MachineState.getMem, hm2, hm1]
  have hBm5 : readB m5 bBase k = readB l1 bBase k := by
    funext r col; have hle := bAddr_le_end_en (bBase := bBase) r.isLt col.isLt
    change (rdW m5 _).toInt = (rdW l1 _).toInt
    rw [hfr_m5 _ (by have := ctx.hb.lt_pow64; omega) (by rcases ctx.hb_hdr with h|h <;> omega),
        hfr_m4 _ (by have := ctx.hb.lt_pow64; omega) (by rcases ctx.hb_hdr with h|h <;> omega)]
    simp [rdW, MachineState.getMem, hmm3, hmm2, hmm1]
  have hcs_m5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m5.getReg r = s.getReg r := fun r hr h1 => by
    have hn5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    have hn6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hrm5 r).trans ((hrm4 r).trans ((hrm3 r hn5).trans ((hrm2 r hn6).trans ((hrm1 r hn5).trans (hcs_l1 r hr h1)))))
  have hkeep_hdr_m5 : ∀ off, (off = 280 ∨ off = 368) → rdW m5 (sb + off) = rdW s (sb + off) := fun off hoff => by
    rw [hfr_m5 (sb + off) (by omega) (by omega), hfr_m4 (sb + off) (by omega) (by omega),
        show rdW m3 (sb + off) = rdW l1 (sb + off) by simp only [rdW, MachineState.getMem, hmm3, hmm2, hmm1],
        hmeml1 (sb + off) (by omega) (by
          rcases hoff with rfl|rfl <;>
            (rintro (h|h|h|h|h|h|h|h) <;> first
              | omega
              | (rcases ctx.hb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.hm_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases h with h|h|h|h|h|h|h|h <;> first | omega | (have hsb := bareissHdr_in_sb h; simp only [InRange] at hsb; omega)))),
        show rdW l0 (sb + off) = rdW s4 (sb + off) by simp only [rdW, MachineState.getMem, hml0],
        hfr4 (sb + off) (by omega) (by omega), hfr3 (sb + off) (by omega) (by omega)]
    simp only [rdW, MachineState.getMem, hm2, hm1]
  have hinv_m5 : AepsInv ctx m5 :=
    ⟨(hcs_m5 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1,
     (hcs_m5 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1,
     (hcs_m5 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1,
     (hcs_m5 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1,
     (hcs_m5 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1,
     (hcs_m5 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1,
     (hcs_m5 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1,
     (hcs_m5 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1,
     (hcs_m5 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1,
     (hcs_m5 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1,
     (hcs_m5 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
     (hkeep_hdr_m5 280 (Or.inl rfl)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.1,
     (hkeep_hdr_m5 368 (Or.inr rfl)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_congr fun l hl => hmem_s_m5 (tb + 28 * (8 * L) + 8 * l) (by omega) (by rintro (h|h|h|h|h|h|h) <;> first | (rcases ctx.hb_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.hm_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.hn_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.he_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.heu_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (omega) | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_congr fun l hl => hmem_s_m5 (tb + 28 * (8 * L) + 8 * l) (by omega) (by rintro (h|h|h|h|h|h|h) <;> first | (rcases ctx.hb_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.hm_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.hn_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.he_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.heu_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (omega) | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega))).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_congr fun l hl => by
        rw [hfr_m5 _ (by omega) (by rcases ctx.htb_hdr with h|h <;> omega),
            hfr_m4 _ (by omega) (by rcases ctx.htb_hdr with h|h <;> omega)]
        simp [rdW, MachineState.getMem, hmm3, hmm2, hmm1]).trans htonel1,
     fun off ho => (hmem_s_m5 (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega) (fun hmod => by have := ctx.hdata_disj _ hmod; omega)).trans (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho),
     hBm5 ▸ hdetl1, hBm5 ▸ hgsl1, ⟨hBm5 ▸ hbdl1, hBm5 ▸ hrowsl1⟩⟩
  have h264_m5 : rdW m5 (sb + 264) = 0#64 := by
    rw [hfr_m5 _ (by omega) (by omega), hwr_m4, getReg_x0]
  have h272_m5 : rdW m5 (sb + 272) = BitVec.ofNat 64 c := by
    rw [hwr_m5, (hrm4 .x5).trans hx5_m3]
  -- 2741: JAL bareiss_gs → 2742
  have hbnds := aeps_bareiss_bounds (readB m5 bBase k) hL30 hk33 hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨b1, rb1, hpcb1, hregb1, hmemb1, hinvb1, hBb1, h264_b1, h272_b1, _, _, hMb1⟩ :=
    aeps_call_bareiss ctx (callIdx := 2741) (retIdx := 2742) (by decide) (by omega) rfl dec_2741 hpcm5
      (pc_jal_bwd (off := 2089280) (by decide) (by decide) (by omega) (by decide)) hinv_m5 hbnds.1 hbnds.2
  -- 2742: JAL primal_block_enum(0, c) → 2743
  obtain ⟨p0, rp0, hpcp0, hmp0, hx1_p0, hrp0⟩ :=
    step_jal_ex (regions := regions) (s := b1) (idx := 2742) (target := lbl_primal_block_enum)
      (by omega) hpcb1 dec_2742 (pc_jal_bwd (off := 2091020) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have hred_win : ∀ t, 0 + 1 ≤ t → t < c →
      2 * |minorB (gramMat (readB m5 bBase k)) (t - 1) t (t - 1)| ≤ bD (gramMat (readB m5 bBase k)) t :=
    fun t h1 h2 => by rw [hBm5]; have h := hredl1 t (by omega) (t - 1) (by omega); rwa [show t - 1 + 1 = t by omega] at h
  have hred_all : ∀ r l, 0 ≤ l → l < r → r < c →
      2 * |minorB (gramMat (readB m5 bBase k)) l r l| ≤ bD (gramMat (readB m5 bBase k)) (l + 1) :=
    fun r l _ hlr hrc => by rw [hBm5]; exact hredl1 r (by omega) l hlr
  have hlov_win : ∀ t, 0 + 1 ≤ t → t < c →
      (99 : Int) * bD (gramMat (readB m5 bBase k)) t ^ 2 -
        (100 : Int) * minorB (gramMat (readB m5 bBase k)) (t - 1) t (t - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat (readB m5 bBase k)) (t + 1) * bD (gramMat (readB m5 bBase k)) (t - 1)) :=
    fun t h1 h2 => by rw [hBm5]; exact hlovl1 t h1 (by omega)
  have peCtx : PrimalEnumCtx regions bBase mBase eBase k L sb tb 0 c (readB m5 bBase k) :=
    { hb := ctx.hb.toRead, hm := ctx.hm.toRead, he := ctx.he,
      htb := ctx.htb.sub (off := 0) (n := 47 * L) (by omega), h_tone := ctx.h_tone,
      hhdr := ctx.hhdr, hL30 := hL30, hac := hc_pos, hck := hc_le_k, hd16 := by omega, hk33 := hk33,
      he_tb := ctx.he_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)),
      he_hdr := ctx.he_hdr, hm_e := ctx.hm_e,
      hm_tb := ctx.hm_tb.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)),
      hm_hdr := ctx.hm_hdr,
      htb_hdr := ctx.htb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr h),
      hdet := hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hgs := hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hrows := hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hred_win := hred_win, hred_all := hred_all, hlov_win := hlov_win }
  obtain ⟨p1, rp1, hpcp1, hregp1, hmemp1, hnz_p1, htail_le_p1, hopt_p1⟩ :=
    run_primal_block_enum peCtx (ret := 2743) (by omega) hpcp0 hx1_p0
      ((hrp0 .x8 (by decide)).trans hinvb1.1)
      ((hrp0 .x9 (by decide)).trans hinvb1.2.1)
      ((hrp0 .x18 (by decide)).trans hinvb1.2.2.1)
      ((hrp0 .x19 (by decide)).trans hinvb1.2.2.2.1)
      ((hrp0 .x21 (by decide)).trans hinvb1.2.2.2.2.1)
      ((hrp0 .x22 (by decide)).trans hinvb1.2.2.2.2.2.1)
      ((hrp0 .x23 (by decide)).trans hinvb1.2.2.2.2.2.2.1)
      ((hrp0 .x24 (by decide)).trans hinvb1.2.2.2.2.2.2.2.1)
      (by rw [show rdW p0 (sb + 264) = rdW b1 (sb + 264) by simp only [rdW, MachineState.getMem, hmp0], h264_b1, h264_m5])
      (by rw [show rdW p0 (sb + 272) = rdW b1 (sb + 272) by simp only [rdW, MachineState.getMem, hmp0], h272_b1, h272_m5])
      (by rw [getS_of_mem_eq hmp0]; exact hinvb1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [getS_of_mem_eq hmp0]; exact hinvb1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [getS_of_mem_eq hmp0]; exact hinvb1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun r col hr hcol => by rw [getS_of_mem_eq hmp0]; exact hMb1 r col hr hcol)
  have hcoeff_bnd := HermiteSVP.EuclidBounds.primal_coeff_le_3275_and_sum_le_9821 (readB m5 bBase k)
    hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc_pos hc_le_k (by omega) (fun r b _ hrc hab hbr => hred_all r b hab hbr hrc) hlov_win
    (fun u => peReadE p1 eBase k L 1 u) htail_le_p1
  have hx_bnd_eu : ∀ t, 0 ≤ t → t < c → |(rdW p1 (eBase + (k + t) * (8 * L))).toInt| < 2 ^ 62 := fun t h1 h2 => by
    have hcb := hcoeff_bnd.1 t h1 h2
    have hpe : peReadE p1 eBase k L 1 t = (rdW p1 (eBase + (k + t) * (8 * L))).toInt := by
      have hcb' : |getS p1 (eAddr eBase k L 1 t) L| ≤ 3275 := hcb
      have hne : eAddr eBase k L 1 t = eBase + (k + t) * (8 * L) := by simp [eAddr]
      rw [← hne]; exact getS_eq_rdW_toInt_of_abs_lt (by omega) (by linarith)
    rw [← hpe]; linarith
  have hsum_eu : (∑ t ∈ Finset.Ico 0 c, (rdW p1 (eBase + (k + t) * (8 * L))).toInt.natAbs) ≤ 9821 := by
    have heq : ∑ t ∈ Finset.Ico 0 c, (rdW p1 (eBase + (k + t) * (8 * L))).toInt.natAbs =
        ∑ t ∈ Finset.Ico 0 c, (peReadE p1 eBase k L 1 t).natAbs :=
      Finset.sum_congr rfl fun t ht => by
        have ht' := Finset.mem_Ico.mp ht
        have hcb' : |getS p1 (eAddr eBase k L 1 t) L| ≤ 3275 := hcoeff_bnd.1 t ht'.1 ht'.2
        have hne : eAddr eBase k L 1 t = eBase + (k + t) * (8 * L) := by simp [eAddr]
        have hpe : peReadE p1 eBase k L 1 t = (rdW p1 (eBase + (k + t) * (8 * L))).toInt := by
          rw [← hne]; exact getS_eq_rdW_toInt_of_abs_lt (by omega) (by linarith)
        rw [hpe]
    rw [heq]
    have h2 := hcoeff_bnd.2
    exact_mod_cast (by simpa [Int.natCast_natAbs] using h2 : ((∑ t ∈ Finset.Ico 0 c, (peReadE p1 eBase k L 1 t).natAbs : Nat) : Int) ≤ 9821)
  -- 2743: JAL primal_euclid_insert(0, c) → 2744
  obtain ⟨e0, re0, hpce0, hme0, hx1_e0, hre0⟩ :=
    step_jal_ex (regions := regions) (s := p1) (idx := 2743) (target := lbl_primal_euclid_insert)
      (by omega) hpcp1 dec_2743 (pc_jal_bwd (off := 2093432) (by decide) (by decide) (by omega) (by decide)) (by decide)
  have hmem_m5_p1 : MemExcept m5 p1 (AepsMod bBase mBase nBase eBase euBuf k L sb tb) :=
    hmemb1.trans ((MemExcept.of_mem_eq hmp0 _).trans (hmemp1.mono fun _ ha => enumMod_to_aepsMod hL30 ha))
  have hcs_p1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → p1.getReg r = m5.getReg r := fun r hr h1 =>
    (hregp1 r hr h1).trans ((hrp0 r h1).trans (hregb1 r hr h1))
  have hBe0 : readB e0 bBase k = readB m5 bBase k := by
    funext r col; have hle := bAddr_le_end_en (bBase := bBase) r.isLt col.isLt
    change (rdW e0 (bAddr bBase k r.val col.val)).toInt = (rdW m5 (bAddr bBase k r.val col.val)).toInt
    rw [show rdW e0 (bAddr bBase k r.val col.val) = rdW p1 (bAddr bBase k r.val col.val) by simp only [rdW, MachineState.getMem, hme0],
        hmemp1 _ (by have := ctx.hb.lt_pow64; omega) (not_enumMod_of_disj
          (ctx.hb_e.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (ctx.hb_tb.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          (ctx.hb_hdr.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))),
        show rdW p0 (bAddr bBase k r.val col.val) = rdW b1 (bAddr bBase k r.val col.val) by simp only [rdW, MachineState.getMem, hmp0]]
    exact congrFun (congrFun hBb1 r) col
  have hB_bnd_m5 : ∀ r col : Fin k, 0 ≤ r.val → r.val < c → (readB m5 bBase k r col).natAbs ≤ 2 ^ 31 := fun r col _ _ => by
    rw [hBm5]; exact aeps_lll_entry_le_2p31 hlt29 (readB l1 bBase k) hdetl1 hgsl1 hredl1 r col
  have hhdr_keep_sm : ∀ off, (off = 264 ∨ off = 272 ∨ off = 280 ∨ off = 368) →
      rdW e0 (sb + off) = rdW m5 (sb + off) := fun off hoff => by
    have hoff6 : off = 264 ∨ off = 272 ∨ off = 280 ∨ off = 288 ∨ off = 296 ∨ off = 368 := by
      rcases hoff with rfl|rfl|rfl|rfl <;> simp
    have hnot_enum : ¬EnumMod eBase k L sb tb (sb + off) :=
      not_enumMod_of_hdr_off ctx.he_hdr ctx.htb_hdr hoff6
    rw [show rdW e0 (sb + off) = rdW p1 (sb + off) by simp only [rdW, MachineState.getMem, hme0],
        hmemp1 (sb + off) (by rcases hoff with rfl|rfl|rfl|rfl <;> omega) hnot_enum,
        show rdW p0 (sb + off) = rdW b1 (sb + off) by simp only [rdW, MachineState.getMem, hmp0]]
    rcases hoff with rfl|rfl|rfl|rfl
    · exact h264_b1
    · exact h272_b1
    · exact hinvb1.2.2.2.2.2.2.2.2.2.2.2.1.trans hinv_m5.2.2.2.2.2.2.2.2.2.2.2.1.symm
    · exact hinvb1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  obtain ⟨eu1, g_eu, U_eu, reu1, hpceu1, hU_uni, hBeu1, hrow_a_eu, hgcd_eu, hBeu1_bnd, hmemeu1, hregeu1, hchain_eu, _⟩ :=
    run_primal_euclid_insert (retIdx := 2744) (stride := 8 * L) (M_B := 2 ^ 31) (S_x := 9821)
      (by omega) hc_pos hc_le_k (by omega) ctx.hb (by have := ctx.hb.word (by nlinarith : 0 < k * k); simpa using this.2.1)
      ctx.heu (by have := ctx.heu.word (by omega : 0 < k); simpa using this.2.1)
      (fun i hi => by
        have hw := (ctx.he.toRead).word (by nlinarith : (k + i) * L < (5 * k + 1) * L)
        have haddr : eBase + (k + i) * (8 * L) = eBase + 8 * ((k + i) * L) := by ring
        rw [haddr]; exact hw)
      (fun i hi => ctx.heu_e.elim (fun h => Or.inr (by nlinarith)) (fun h => Or.inl (by nlinarith)))
      (fun i hi => ctx.he_hdr.elim (fun h => by nlinarith) (fun h => by nlinarith))
      (by have hw := ctx.hhdr.slot (off := 33) (by decide); exact ⟨hw.1, hw.2.1, hw.2.2.2⟩)
      (by have hw := ctx.hhdr.slot (off := 34) (by decide); exact ⟨hw.1, hw.2.1, hw.2.2.2⟩)
      (by have hw := ctx.hhdr.slot (off := 38) (by decide); exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩)
      (by have hw := ctx.hhdr.slot (off := 41) (by decide); exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩)
      (by have hw := ctx.hhdr.slot (off := 46) (by decide); exact ⟨hw.1, hw.2.1, hw.2.2.2⟩)
      (ctx.hb_eu.elim (fun h => Or.inr (by nlinarith)) (fun h => Or.inl h))
      (fun off ho => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl|rfl|rfl|rfl|rfl <;> (rcases ctx.hb_hdr with h|h <;> [exact Or.inr (by nlinarith); exact Or.inl (by nlinarith)]))
      (fun off ho => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl|rfl|rfl|rfl|rfl <;> (rcases ctx.heu_hdr with h|h <;> [exact Or.inr (by omega); exact Or.inl (by omega)]))
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      (by decide) (by norm_num) e0 hpce0 hx1_e0
      ((hre0 .x8 (by decide)).trans ((hcs_p1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv_m5.1))
      ((hre0 .x18 (by decide)).trans ((hcs_p1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv_m5.2.2.1))
      ((hre0 .x19 (by decide)).trans ((hcs_p1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv_m5.2.2.2.1))
      ((hre0 .x21 (by decide)).trans ((hcs_p1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv_m5.2.2.2.2.1))
      ((hre0 .x23 (by decide)).trans ((hcs_p1 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv_m5.2.2.2.2.2.2.1))
      ((hre0 .x27 (by decide)).trans ((hcs_p1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv_m5.2.2.2.2.2.2.2.2.2.2.1))
      ((hhdr_keep_sm 264 (Or.inl rfl)).trans h264_m5)
      ((hhdr_keep_sm 272 (Or.inr (Or.inl rfl))).trans h272_m5)
      ((hhdr_keep_sm 368 (Or.inr (Or.inr (Or.inr rfl)))).trans hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by simpa [rdW, MachineState.getMem, hme0] using hx_bnd_eu)
      (by simpa [rdW, MachineState.getMem, hme0] using hsum_eu)
      (by rw [hBe0]; exact hB_bnd_m5)
  -- 2744: JAL x0 lbl_aeps_ret (2788)
  obtain ⟨sf, r_j, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (s := eu1) (idx := 2744) (target := lbl_aeps_ret)
      (by omega) hpceu1 dec_2744 (pc_jal_fwd (idx := 2744) (target := lbl_aeps_ret) (off := 176) (by decide) (by decide))
  have hB_sf : readB sf bBase k = readB eu1 bBase k := readB_of_mem_eq hmf
  have hdet_sf : (Matrix.of (readB sf bBase k)).det ≠ 0 := by
    rw [hB_sf, hBeu1, hBe0]
    exact det_rowTr_ne (readB m5 bBase k) hU_uni hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hx_eq_e0 : ∀ t, 0 ≤ t → t < c →
      (rdW e0 (eBase + (k + t) * (8 * L))).toInt = peReadE p1 eBase k L 1 t := by
    intro t ht1 ht2
    have hne : eAddr eBase k L 1 t = eBase + (k + t) * (8 * L) := by simp [eAddr]
    have hm_e0 : rdW e0 (eBase + (k + t) * (8 * L)) = rdW p1 (eBase + (k + t) * (8 * L)) := by
      simp [rdW, MachineState.getMem, hme0]
    have hcb' : |getS p1 (eAddr eBase k L 1 t) L| ≤ 3275 := hcoeff_bnd.1 t ht1 ht2
    rw [hm_e0, ← hne]
    exact (getS_eq_rdW_toInt_of_abs_lt (by omega) (by linarith)).symm
  have hgs_sf : ∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (2 : ℚ) ^ 59 := by
    have hpr_le : primalSqNormQ (readB m5 bBase k) 0 c (fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt) ≤ (2 : ℚ) ^ 59 := by
      rw [← primalBlockTail_eq_primalSqNormQ (readB m5 bBase k) hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc_le_k]
      have hcongr : primalBlockTail (readB m5 bBase k) c (fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt) 0 =
          primalBlockTail (readB m5 bBase k) c (fun t => peReadE p1 eBase k L 1 t) 0 := by
        unfold primalBlockTail
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' := Finset.mem_Ico.mp hs
        split_ifs with hsk
        · congr 1; congr 1
          dsimp only
          rw [hx_eq_e0 s hs'.1 hs'.2]
          congr 1
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu' := Finset.mem_Ico.mp hu
          split_ifs with huk
          · rw [hx_eq_e0 u (by omega) hu'.2]
          · rfl
        · rfl
      rw [hcongr]
      exact htail_le_p1.trans (hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (by omega))
    have hchain_sf : HermiteSVP.EuclidGS.IsPrimalEuclidChain k 0 (c - 1) (readB m5 bBase k) (readB sf bBase k)
        (fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt) := by
      rw [hB_sf, ← hBe0]; exact hchain_eu
    exact primal_euclid_gsSqQ_le (readB m5 bBase k) (readB sf bBase k) _
      hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc_pos hc_le_k
      hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpr_le hchain_sf
  have hbd_sf : BlllBdBounds (readB sf bBase k) := by
    refine ⟨fun t ht ht31 => ?_, fun hk32 => by omega, fun hk33 => by omega⟩
    have ht28 : t ≤ 28 := by omega
    calc (bD (gramMat (readB sf bBase k)) t : ℚ)
        ≤ ((2 : ℚ) ^ 59) ^ t := bD_le_pow (readB sf bBase k) hdet_sf (by norm_num) hgs_sf ht
      _ ≤ ((2 : ℚ) ^ 59) ^ 28 := pow_le_pow_right₀ (by norm_num) ht28
      _ ≤ (2 : ℚ) ^ 1736 := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by decide)
  have hrows_sf : ∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ (2 : ℚ) ^ 108 := by
    intro r hr
    by_cases hrc : r < c
    · have h1 := rowSqQ_le_of_entry_bound (readB sf bBase k) hr (M := 9821 * 2 ^ 31)
        (fun col => by rw [hB_sf]; exact hBeu1_bnd ⟨r, hr⟩ col (Nat.zero_le _) hrc)
      have hk33q : (k : ℚ) ≤ 33 := by exact_mod_cast hk33
      have hnum : (33 : ℚ) * ((9821 * 2 ^ 31 : Nat) : ℚ) ^ 2 ≤ (2 : ℚ) ^ 108 := by norm_num
      exact h1.trans ((mul_le_mul_of_nonneg_right hk33q (by positivity)).trans hnum)
    · have hrow_eq : rowSqQ (readB sf bBase k) r hr = rowSqQ (readB m5 bBase k) r hr := by
        rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
        refine Finset.sum_congr rfl fun col _ => ?_
        rw [hB_sf, hBeu1, hBe0, rowTr_eq_of_ge_c (readB m5 bBase k) hU_uni r (by omega) col]
      rw [hrow_eq]; exact hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r hr
  have hg_ne : g_eu.toInt ≠ 0 := by
    obtain ⟨u0, hu0_a, hu0_c, hu0_ne⟩ := hnz_p1
    intro hg0
    have hgcd0 : ((Finset.Ico 0 c).gcd fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt.natAbs) = 0 := by
      rw [← hgcd_eu, hg0]; rfl
    have hu0_zero : (rdW e0 (eBase + (k + u0) * (8 * L))).toInt.natAbs = 0 := by
      have hdvd := Finset.gcd_dvd (Finset.mem_Ico.mpr ⟨hu0_a, hu0_c⟩) (f := fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt.natAbs)
      rw [hgcd0, zero_dvd_iff] at hdvd
      exact hdvd
    rw [hx_eq_e0 u0 hu0_a hu0_c, Int.natAbs_eq_zero] at hu0_zero
    exact hu0_ne hu0_zero
  have hlll_spec : OpSpec k hermiteR (.lll 0 k) (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB l1 bBase k))ᵀ := by
    apply opSpec_lll_of_blll_lovasz (by rw [← hBl0]; exact hunim_l1)
    intro i j hai hij hjc hi hj
    rw [gsNormSq_transpose_eq (readB l1 bBase k) hdetl1 ⟨i, hi⟩,
        gsNormSq_transpose_eq (readB l1 bBase k) hdetl1 ⟨j, hj⟩]
    dsimp only
    have hq : (gsSqQ (readB l1 bBase k) i hi : ℝ) ≤
        (((50 / 37 : ℚ) ^ (j - i) * gsSqQ (readB l1 bBase k) j hj : ℚ) : ℝ) := by
      exact_mod_cast hgsrat_l1 i j hai hij.le hjc
    simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using hq
  have hpr_spec : OpSpec k hermiteR (.primalSvp 0 c) (Matrix.of (readB l1 bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ := by
    have hB_eu_l1 : readB sf bBase k = rowTr (readB l1 bBase k) U_eu := by
      rw [hB_sf, hBeu1, hBe0, hBm5]
    refine opSpec_primal_of_pe_euclid hdetl1 hc_pos hc_le_k hc_le_16 hU_uni hB_eu_l1 hg_ne
      (fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt)
      (fun col => by
        rw [hB_sf]
        simpa [hBe0, hBm5] using hrow_a_eu col)
      (fun y hy => by
        have hcongr : primalBlockTail (readB l1 bBase k) c (fun t => (rdW e0 (eBase + (k + t) * (8 * L))).toInt) 0 =
            primalBlockTail (readB m5 bBase k) c (fun t => peReadE p1 eBase k L 1 t) 0 := by
          rw [hBm5]
          unfold primalBlockTail
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs' := Finset.mem_Ico.mp hs
          split_ifs with hsk
          · congr 1; congr 1
            dsimp only
            rw [hx_eq_e0 s hs'.1 hs'.2]
            congr 1
            refine Finset.sum_congr rfl fun u hu => ?_
            have hu' := Finset.mem_Ico.mp hu
            split_ifs with huk
            · rw [hx_eq_e0 u (by omega) hu'.2]
            · rfl
          · rfl
        rw [hcongr, ← hBm5]
        exact hopt_p1 y hy)
  have hexec_small : ExecOps k hermiteR (compile false 0 k (treeSmall k))
      (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ :=
    execOps_treeSmall_of_lll_primal hlll_spec hpr_spec
  have hmem_s_sf : MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) :=
    hmem_s_m5.trans (hmem_m5_p1.trans ((MemExcept.of_mem_eq hme0 _).trans ((hmemeu1.mono fun addr ha => by
      rcases ha with h|h|h|h
      · exact Or.inl ⟨h.1, by have : bBase + 8 * k * k = bBase + 8 * (k * k) := (by ring); omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))).trans (MemExcept.of_mem_eq hmf _))))
  have hcs : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r := fun r hr h1 =>
    (hrf r).trans ((hregeu1 r hr h1).trans ((hre0 r h1).trans ((hcs_p1 r hr h1).trans (hcs_m5 r hr h1))))
  have r_small_all := ((((((GuardedRunsLe.of_exact (r1.thenDo (r2.thenDo (r3.thenDo r4)))).thenDo ((GuardedRunsLe.of_exact rl0).thenDo rl1)).thenDo ((GuardedRunsLe.of_exact (rm1.thenDo rm2)).thenDo (rm3.thenDo (GuardedRunsLe.of_exact (rm4.thenDo rm5))))).thenDo rb1).thenDo ((GuardedRunsLe.of_exact rp0).thenDo rp1)).thenDo ((GuardedRunsLe.of_exact re0).thenDo reu1)).thenDo (GuardedRunsLe.of_exact r_j)
  have hbar_eq : cBareissExact k L = cBlllBareiss k L := rfl
  refine ⟨sf, r_small_all.mono
      (by simp only [cAepsSmall, c, Nat.sub_zero, hbar_eq]; omega)
      (by simp only [cAepsSmall, c, Nat.sub_zero, hbar_eq, instructionCycles]; omega),
    hpcf, hcs, hmem_s_sf,
    ⟨(hcs .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1,
     (hcs .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1,
     (hcs .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1,
     (hcs .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1,
     (hcs .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1,
     (hcs .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1,
     (hcs .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1,
     (hcs .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1,
     (hcs .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1,
     (hcs .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1,
     (hcs .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
     (show rdW sf (sb + 280) = rdW eu1 (sb + 280) by simp only [rdW, MachineState.getMem, hmf]).trans ((hmemeu1 (sb + 280) (by omega) (not_euclidMod_of_hdr_off ctx.hb_hdr ctx.heu_hdr (Or.inr (Or.inr (Or.inl rfl))))).trans ((hhdr_keep_sm 280 (Or.inr (Or.inr (Or.inl rfl)))).trans hinv_m5.2.2.2.2.2.2.2.2.2.2.2.1)),
     (show rdW sf (sb + 368) = rdW eu1 (sb + 368) by simp only [rdW, MachineState.getMem, hmf]).trans ((hmemeu1 (sb + 368) (by omega) (not_euclidMod_of_hdr_off ctx.hb_hdr ctx.heu_hdr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))).trans ((hhdr_keep_sm 368 (Or.inr (Or.inr (Or.inr rfl)))).trans hinv_m5.2.2.2.2.2.2.2.2.2.2.2.2.1)),
     (getS_congr fun l hl => hmem_s_sf _ (by omega) (not_aepsMod_tb_zero_one ctx ⟨by omega, by omega⟩)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_congr fun l hl => hmem_s_sf _ (by omega) (not_aepsMod_tb_zero_one ctx ⟨by omega, by omega⟩)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     (getS_congr fun l hl => hmem_s_sf _ (by omega) (not_aepsMod_tb_zero_one ctx ⟨by omega, by omega⟩)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     fun off ho => (hmem_s_sf (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega)
       (fun hmod => by have := ctx.hdata_disj _ hmod; omega)).trans (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho),
     hdet_sf, hgs_sf, ⟨hbd_sf, hrows_sf⟩⟩,
    (hmem_s_sf (sb + 256) (by omega) (not_aepsMod_sb256 ctx)).trans h256,
    hexec_small⟩

/-! ## 7. Entry/Exit Helpers (`53..72`) -/

/-- Top-level `dim-33` RV64IM execution theorem (`0..72`):
given `aeps_transpose` (`33..52`) and `DualEnumContract`, executes the entire `dim-33`
binary from entry (`PC = 4096`) to `ECALL` at `idx = 72` (`x5 = 1`, `x10 = 0`), producing
a valid reduced vector in `outBase[0..k)` matching `ScheduleSoundness.ExecOps` and
satisfying `EntriesFit 63`. -/
theorem run_dim33_program {regions : MemoryRegions}
    {inPtr outBase sb bBase tb eBase mBase nBase euBuf dataBase k L : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hb_eq : bBase = inPtr + 8)
    (htb_eq : tb = sb + 512)
    (he_eq : eBase = tb + 48 * (8 * L))
    (hm_eq : mBase = eBase + (5 * k + 1) * (8 * L))
    (hout_ok : BufOk regions outBase k true)
    (hdisj_b_out : bBase + 8 * k ≤ outBase ∨ outBase + 8 * k ≤ bBase)
    {s : State}
    (htranspose : ∀ s0 : State,
      s0.pc = BitVec.ofNat 64 (4096 + 4 * 33) →
      s0.getReg .x8 = BitVec.ofNat 64 k →
      s0.getReg .x9 = BitVec.ofNat 64 L →
      s0.getReg .x18 = BitVec.ofNat 64 (8 * L) →
      s0.getReg .x19 = BitVec.ofNat 64 bBase →
      s0.getReg .x20 = BitVec.ofNat 64 outBase →
      s0.getReg .x21 = BitVec.ofNat 64 sb →
      s0.getReg .x22 = BitVec.ofNat 64 tb →
      s0.getReg .x23 = BitVec.ofNat 64 eBase →
      s0.getReg .x24 = BitVec.ofNat 64 mBase →
      s0.getReg .x25 = 99#64 →
      s0.getReg .x26 = 100#64 →
      s0.getReg .x27 = BitVec.ofNat 64 (8 * k) →
      getS s0 (tb + 28 * (8 * L)) L = 0 →
      getS s0 (tb + 28 * (8 * L)) (2 * L) = 0 →
      getS s0 (tb + 30 * (8 * L)) L = 1 →
      readB s0 bBase k = readB s bBase k →
      ∃ (s1 : State) (cy : Nat),
        GuardedRunsLe regions s0 s1 cy cy ∧
        cy ≤ 2 + k * (5 + 17 * k) ∧
        s1.pc = BitVec.ofNat 64 (4096 + 4 * 53) ∧
        (∀ r, IsCalleeSaved r → s1.getReg r = s0.getReg r) ∧
        MemExcept s0 s1 (fun a => InRange a bBase (bBase + 8 * k * k)) ∧
        (∀ r c : Fin k, readB s1 bBase k r c = readB s0 bBase k c r) ∧
        (Matrix.of (readB s1 bBase k)).det ≠ 0 ∧
        (∀ t (ht : t < k), gsSqQ (readB s1 bBase k) t ht ≤ (2 : ℚ) ^ 59) ∧
        BlllBdBounds (readB s1 bBase k) ∧
        (∀ r (hr : r < k), rowSqQ (readB s1 bBase k) r hr ≤ (2 : ℚ) ^ 65))
    (hstep : AepsStepContract ctx)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 inPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 k)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 sb)
    (hdata : ∀ off, off + 7 < dataLen → rdW s (dataBase + off) = image.dataWord off) :
    ∃ (sf : State) (cy : Nat) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions s sf cy cy ∧
      cy ≤ (39 + (3 + 6 * (2 * L)) + (3 + 6 * L)) + (2 + k * (5 + 17 * k)) + 3 +
        cAepsExec k L + (2 + 8 * k + 1) + 2 ∧
      fetch Gen.image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧
      sf.getReg .x10 = 0#64 ∧
      (Matrix.of Bf).det ≠ 0 ∧
      EntriesFit 63 (fun i j => Bf j i) ∧
      ExecOps k hermiteR (if k < 29 then compile false 0 k (treeSmall k) else schedOps k)
        (Matrix.of (fun r c => readB s bBase k c r))ᵀ (Matrix.of Bf)ᵀ ∧
      (∀ j : Nat, (hj : j < k) → (rdW sf (outBase + 8 * j)).toInt = Bf ⟨0, by omega⟩ ⟨j, hj⟩) := by
  have hk2 := ctx.hk2; have hk33 := ctx.hk33; have hL30 := ctx.hL30
  have hm_lt : mBase < 2 ^ 64 := by
    have := ctx.hm.lt_pow64
    have htri : 1 ≤ k * (k + 1) / 2 := by
      have : 2 ≤ k * (k + 1) := by nlinarith
      omega
    have hpos : 0 < k * (k + 1) / 2 * L := by nlinarith
    omega
  obtain ⟨s0, r0, hpc0, hmem0, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, htz, htz2, hto⟩ :=
    aeps_entry_init hL30 hk33 hb_eq htb_eq he_eq hm_eq ctx.htb hm_lt hpc hx10 hx11 hx12 hx15
  have hB0_s : readB s0 bBase k = readB s bBase k := by
    funext r c
    have hrc := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt
    have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
    change (rdW s0 _).toInt = (rdW s _).toInt
    exact congrArg BitVec.toInt (hmem0 (bAddr bBase k r.val c.val) (by have := ctx.hb.lt_pow64; omega) (by
      rcases ctx.hb_tb with h|h <;> simp only [InRange] <;> omega))
  obtain ⟨s1, cy_tr, rtr, hcy_tr, hpc1, hreg1, hmem1, htr_eq, hdet1, hgs1, hbd1, hrows1⟩ :=
    htranspose s0 hpc0 h8 h9 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 htz htz2 hto hB0_s
  -- 53..54: k ≥ 2, so BNE x8 1 jumps to 60 (lbl_k_ge2)
  obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 53) (rd := .x5) (val := 1#64) (by omega) hpc1 dec_53 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ := step_br_ex (regions := regions) (s := b1) (idx := 54) (target := lbl_k_ge2) (by omega) hpcb1 dec_54 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [(hrb1 .x8 (by decide)).trans ((hreg1 .x8 (by simp [IsCalleeSaved])).trans h8), hx5_b1]
        have hne : BitVec.ofNat 64 k ≠ 1#64 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ite_true, hpcb1]
        rw [show (24 : BitVec 13) = BitVec.ofNat 13 24 from rfl]
        exact congrArg b1.setPC (pc_branch_fwd (idx := 54) (target := lbl_k_ge2) (off := 24) (by decide) (by decide)))
  -- 60: JAL x1 lbl_aeps_exec (2719), ret 61
  obtain ⟨e0, re0, hpce0, hme0, hx1_e0, hre0⟩ :=
    step_jal_ex (regions := regions) (s := b2) (idx := lbl_k_ge2) (target := lbl_aeps_exec)
      (by unfold lbl_k_ge2; omega) hpcb2 dec_60 (pc_jal_fwd (idx := lbl_k_ge2) (target := lbl_aeps_exec) (off := 10636) (by decide) (by decide)) (by decide)
  have hme0_s1 : e0.mem = s1.mem := hme0.trans (hmb2.trans hmb1)
  have hreg_e0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → e0.getReg r = s0.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hre0 r h1).trans ((hrb2 r).trans ((hrb1 r hn).trans (hreg1 r hr)))
  have hkeep_tb : ∀ l, l < 31 * L → rdW e0 (tb + 8 * l) = rdW s0 (tb + 8 * l) := fun l hl => by
    rw [show rdW e0 (tb + 8 * l) = rdW s1 (tb + 8 * l) by simp only [rdW, MachineState.getMem, hme0_s1]]
    have hmul : bBase + 8 * k * k = bBase + 8 * (k * k) := by ring
    have hL30 := ctx.hL30
    exact hmem1 (tb + 8 * l) (by have := ctx.htb.lt_pow64; omega) (by rintro ⟨hlo, hhi⟩; rcases ctx.hb_tb with h|h <;> omega)
  have hdata_e0 : ∀ off, off + 7 < dataLen → rdW e0 (dataBase + off) = image.dataWord off := fun off ho => by
    rw [show rdW e0 (dataBase + off) = rdW s1 (dataBase + off) by simp only [rdW, MachineState.getMem, hme0_s1],
        hmem1 (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega) (fun h => by
          have hmul : bBase + 8 * k * k = bBase + 8 * (k * k) := by ring
          have := ctx.hdata_disj (dataBase + off) (Or.inl (by simp only [InRange] at h ⊢; omega)); omega),
        hmem0 (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega) (by
          have := ctx.hdata_disj (tb + 31 * (8 * L)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange]; omega, by simp only [InRange]; omega⟩)))))); simp only [InRange]; omega)]
    exact hdata off ho
  obtain ⟨e1, re1, hpce1, hrege1, _, hdet_e1, hrows_e1, hexec_e1⟩ :=
    run_aeps_exec ctx hstep
      (fun s_sm hlt29 hpc_sm hinv_sm h256_sm hB_sm =>
        aeps_small_path ctx hlt29 hpc_sm hinv_sm h256_sm
          (fun r hr => by
            rw [hB_sm, readB_of_mem_eq hme0_s1]; exact hrows1 r hr))
      (ret := 61) (by omega) hpce0 hx1_e0
      ((hreg_e0 .x8 (by simp [IsCalleeSaved]) (by decide)).trans h8)
      ((hreg_e0 .x9 (by simp [IsCalleeSaved]) (by decide)).trans h9)
      ((hreg_e0 .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18)
      ((hreg_e0 .x19 (by simp [IsCalleeSaved]) (by decide)).trans h19)
      ((hreg_e0 .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21)
      ((hreg_e0 .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22)
      ((hreg_e0 .x23 (by simp [IsCalleeSaved]) (by decide)).trans h23)
      ((hreg_e0 .x24 (by simp [IsCalleeSaved]) (by decide)).trans h24)
      ((hreg_e0 .x25 (by simp [IsCalleeSaved]) (by decide)).trans h25)
      ((hreg_e0 .x26 (by simp [IsCalleeSaved]) (by decide)).trans h26)
      ((hreg_e0 .x27 (by simp [IsCalleeSaved]) (by decide)).trans h27)
      ((getS_congr fun l hl => by rw [show tb + 28 * (8 * L) + 8 * l = tb + 8 * (28 * L + l) by ring]; exact hkeep_tb (28 * L + l) (by omega)).trans htz)
      ((getS_congr fun l hl => by rw [show tb + 28 * (8 * L) + 8 * l = tb + 8 * (28 * L + l) by ring]; exact hkeep_tb (28 * L + l) (by omega)).trans htz2)
      ((getS_congr fun l hl => by rw [show tb + 30 * (8 * L) + 8 * l = tb + 8 * (30 * L + l) by ring]; exact hkeep_tb (30 * L + l) (by omega)).trans hto)
      hdata_e0
      (by rw [readB_of_mem_eq hme0_s1]; exact hdet1)
      (by rw [readB_of_mem_eq hme0_s1]; exact hgs1)
      (by rw [readB_of_mem_eq hme0_s1]; exact hbd1)
      (fun r hr => (by rw [readB_of_mem_eq hme0_s1]; exact hrows1 r hr : rowSqQ (readB e0 bBase k) r hr ≤ (2 : ℚ) ^ 65).trans (by norm_num))
  -- 61..69: copy row 0 → outBase; 70..72: exit(0)
  obtain ⟨c1, rc1, hpcc1, hcopy_out⟩ :=
    aeps_copy_out (ctx.hb.sub (off := 0) (n := k) (by nlinarith)).toRead hout_ok hdisj_b_out (by omega) hpce1
      ((hrege1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans ((hreg_e0 .x8 (by simp [IsCalleeSaved]) (by decide)).trans h8))
      ((hrege1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans ((hreg_e0 .x19 (by simp [IsCalleeSaved]) (by decide)).trans h19))
      ((hrege1 .x20 (by simp [IsCalleeSaved]) (by decide)).trans ((hreg_e0 .x20 (by simp [IsCalleeSaved]) (by decide)).trans h20))
  obtain ⟨sf, rf, hfetch_f, hx5_f, hx10_f, hmsf⟩ := aeps_exit_ecall hpcc1
  have hB0_eq : readB e0 bBase k = fun r c => readB s bBase k c r := by
    funext r c
    have h1 : readB e0 bBase k r c = readB s1 bBase k r c := by
      simp [readB, rdW, MachineState.getMem, hme0_s1]
    have h2 : readB s0 bBase k c r = readB s bBase k c r := by
      have hrc := bAddr_le_end_en (bBase := bBase) c.isLt r.isLt
      have hge : bBase ≤ bAddr bBase k c.val r.val := Nat.le_add_right _ _
      change (rdW s0 _).toInt = (rdW s _).toInt
      exact congrArg BitVec.toInt (hmem0 (bAddr bBase k c.val r.val) (by have := ctx.hb.lt_pow64; omega) (by
        rcases ctx.hb_tb with h|h <;> simp only [InRange] <;> omega))
    rw [h1, htr_eq r c, h2]
  exact ⟨sf, _, readB e1 bBase k,
    ((((r0.thenDo rtr).thenDo ((GuardedRunsLe.of_exact (rb1.thenDo (rb2.thenDo re0))).mono (st2 := 3) (cy2 := 3) (by omega) (by simp only [instructionCycles]; omega))).thenDo re1).thenDo rc1).thenDo rf,
    by omega, hfetch_f, hx5_f, hx10_f, hdet_e1,
    entriesFit_63_of_rowSqQ_le (readB e1 bBase k) hrows_e1,
    by rwa [hB0_eq] at hexec_e1,
    fun j hj => by
      rw [show rdW sf (outBase + 8 * j) = rdW c1 (outBase + 8 * j) by simp [rdW, MachineState.getMem, hmsf],
          hcopy_out j hj]
      simp [readB, bAddr]⟩

/-- Wrapper around `run_dim33_program` that discharges `htranspose` directly via
`aeps_transpose` given the initial transposed-basis invariants. -/
theorem run_dim33_of_init {regions : MemoryRegions}
    {inPtr outBase sb bBase tb eBase mBase nBase euBuf dataBase k L : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hb_eq : bBase = inPtr + 8)
    (htb_eq : tb = sb + 512)
    (he_eq : eBase = tb + 48 * (8 * L))
    (hm_eq : mBase = eBase + (5 * k + 1) * (8 * L))
    (hout_ok : BufOk regions outBase k true)
    (hdisj_b_out : bBase + 8 * k ≤ outBase ∨ outBase + 8 * k ≤ bBase)
    (hstep : AepsStepContract ctx)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 inPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 k)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 sb)
    (hdata : ∀ off, off + 7 < dataLen → rdW s (dataBase + off) = image.dataWord off)
    (hdet0 : (Matrix.of (fun r c : Fin k => readB s bBase k c r)).det ≠ 0)
    (hgs0 : ∀ t (ht : t < k), gsSqQ (fun r c : Fin k => readB s bBase k c r) t ht ≤ (2 : ℚ) ^ 59)
    (hbd0 : BlllBdBounds (fun r c : Fin k => readB s bBase k c r))
    (hrows0 : ∀ r (hr : r < k), rowSqQ (fun r c : Fin k => readB s bBase k c r) r hr ≤ (2 : ℚ) ^ 65) :
    ∃ (sf : State) (cy : Nat) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions s sf cy cy ∧
      cy ≤ (39 + (3 + 6 * (2 * L)) + (3 + 6 * L)) + (2 + k * (5 + 17 * k)) + 3 +
        cAepsExec k L + (2 + 8 * k + 1) + 2 ∧
      fetch Gen.image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧
      sf.getReg .x10 = 0#64 ∧
      (Matrix.of Bf).det ≠ 0 ∧
      EntriesFit 63 (fun i j => Bf j i) ∧
      ExecOps k hermiteR (if k < 29 then compile false 0 k (treeSmall k) else schedOps k)
        (Matrix.of (fun r c => readB s bBase k c r))ᵀ (Matrix.of Bf)ᵀ ∧
      (∀ j : Nat, (hj : j < k) → (rdW sf (outBase + 8 * j)).toInt = Bf ⟨0, by omega⟩ ⟨j, hj⟩) := by
  exact run_dim33_program ctx hb_eq htb_eq he_eq hm_eq hout_ok hdisj_b_out (s := s)
    (fun s0 hpc0 hx8 hx9 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 htz htz2 hto hB0_s => by
      obtain ⟨s1, cy, rcy, hcy, hpc1, hreg1, hmem1, htr_eq⟩ :=
        aeps_transpose ctx.hb ctx.hk33 hpc0 hx8 hx19 hx27
      have hB1_eq : readB s1 bBase k = fun r c => readB s bBase k c r := by
        funext r c
        rw [htr_eq r c, hB0_s]
      exact ⟨s1, cy, rcy, hcy, hpc1, hreg1, hmem1, htr_eq,
        by rw [hB1_eq]; exact hdet0, by rw [hB1_eq]; exact hgs0, by rw [hB1_eq]; exact hbd0, by rw [hB1_eq]; exact hrows0⟩)
    hstep hpc hx10 hx11 hx12 hx15 hdata

/-! ## 11. Dispatch → `AepsStepContract` Wiring & Total Cycle Budget (`≤ 2e20`) -/

/-- Uniform upper bound on `cAepsOps k L ops` from per-kind cycle caps. -/
theorem cAepsOps_le_of_caps (k L M_lll M_pr M_du : Nat) (ops : List AepsOp)
    (hlll : ∀ a c, a < c → c ≤ k → cAepsOp k L (.lll a c) ≤ M_lll)
    (hpr : ∀ a c, a < c → c ≤ k → c - a ≤ 16 → cAepsOp k L (.primalSvp a c) ≤ M_pr)
    (hdu : ∀ a c, a < c → c ≤ k → c - a ≤ 16 → cAepsOp k L (.dualSvp a c) ≤ M_du)
    (hwf : ∀ op ∈ ops, match op with
      | .lll a c => a < c ∧ c ≤ k
      | .primalSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16
      | .dualSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16) :
    cAepsOps k L ops ≤ 2 +
      (ops.countP fun | .lll _ _ => true | _ => false) * M_lll +
      (ops.countP fun | .primalSvp _ _ => true | _ => false) * M_pr +
      (ops.countP fun | .dualSvp _ _ => true | _ => false) * M_du := by
  induction ops with
  | nil => simp [cAepsOps]
  | cons op rest ih =>
    have hop_wf := hwf op (by simp)
    have hrest_wf : ∀ o ∈ rest, match o with
      | .lll a c => a < c ∧ c ≤ k
      | .primalSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16
      | .dualSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16 :=
      fun o ho => hwf o (by simp [ho])
    have hih := ih hrest_wf
    cases op with
    | lll a c =>
      have hcap := hlll a c hop_wf.1 hop_wf.2
      simp only [cAepsOps, List.countP_cons, ite_true, Bool.false_eq_true, ite_false,
        Nat.add_zero, Nat.add_mul, Nat.one_mul] at hih ⊢
      omega
    | primalSvp a c =>
      have hcap := hpr a c hop_wf.1 hop_wf.2.1 hop_wf.2.2
      simp only [cAepsOps, List.countP_cons, ite_true, Bool.false_eq_true, ite_false,
        Nat.add_zero, Nat.add_mul, Nat.one_mul] at hih ⊢
      omega
    | dualSvp a c =>
      have hcap := hdu a c hop_wf.1 hop_wf.2.1 hop_wf.2.2
      simp only [cAepsOps, List.countP_cons, ite_true, Bool.false_eq_true, ite_false,
        Nat.add_zero, Nat.add_mul, Nat.one_mul] at hih ⊢
      omega

/-- Total cycle-budget bound for `run_dim33_program` (`≤ 2e20`) across all `2 ≤ k ≤ 33`,
parameterized only on the per-kind caps `cBlockLLL`, `cBareiss`, `cSrRow`, and `cPrimalBlockEnum`. -/
theorem aeps_total_cycles_le_2e20 {k : Nat} (hk2 : 2 ≤ k) (hk33 : k ≤ 33)
    (hblll : cBlockLLL k 30 ≤ 45 * 10 ^ 17)
    (hbar : cBlllBareiss k 30 ≤ 31 * 10 ^ 9)
    (hsr : cSrRow k 30 ≤ 11 * 10 ^ 11)
    (hpe : ∀ d ≤ 16, cPrimalBlockEnum d 30 ≤ 22 * 10 ^ 17) :
    (39 + (3 + 6 * (2 * 30)) + (3 + 6 * 30)) + (2 + k * (5 + 17 * k)) + 3 +
      cAepsExec k 30 + (2 + 8 * k + 1) + 2 + 1 ≤ 200000000000000000000 := by
  have heu_cap : ∀ d ≤ 16, cPrimalEuclid k d ≤ 4 * 10 ^ 6 := by
    intro d hd; unfold cPrimalEuclid cEuclidGcd; nlinarith
  have hlll_cap : ∀ a c, a < c → c ≤ k → cAepsOp k 30 (.lll a c) ≤ 46 * 10 ^ 17 := by
    intro a c _ _; simp only [cAepsOp]; omega
  have hpr_cap : ∀ a c, a < c → c ≤ k → c - a ≤ 16 →
      cAepsOp k 30 (.primalSvp a c) ≤ 23 * 10 ^ 17 := by
    intro a c _ _ hd
    have hpe' := hpe (c - a) hd
    have heu' := heu_cap (c - a) hd
    simp only [cAepsOp]; omega
  have hdu_cap : ∀ a c, a < c → c ≤ k → c - a ≤ 16 →
      cAepsOp k 30 (.dualSvp a c) ≤ 0 := by
    intro a c _ _ _; simp only [cAepsOp]; omega
  have htr_le : 2 + k * (5 + 17 * k) ≤ 19000 := by
    have : k * (5 + 17 * k) ≤ 33 * (5 + 17 * 33) := by
      exact Nat.mul_le_mul hk33 (by omega)
    omega
  by_cases hlt29 : k < 29
  · have hpe' := hpe (min k 16) (Nat.min_le_right k 16)
    have heu' := heu_cap (min k 16) (Nat.min_le_right k 16)
    have hsmall : cAepsExec k 30 ≤ 7 * 10 ^ 18 := by
      simp only [cAepsExec, ite_eq_left hlt29, cAepsSmall]
      omega
    omega
  · have hk29 : 29 ≤ k := by omega
    have hwf := schedOps_wf k hk29 hk33
    have hops := cAepsOps_le_of_caps k 30 (46 * 10 ^ 17) (23 * 10 ^ 17) 0
      (schedOps k) hlll_cap hpr_cap hdu_cap hwf
    let fL : AepsOp → Bool := fun | .lll _ _ => true | _ => false
    let fP : AepsOp → Bool := fun | .primalSvp _ _ => true | _ => false
    let fD : AepsOp → Bool := fun | .dualSvp _ _ => true | _ => false
    have hcounts : (schedOps k).countP fL * (46 * 10 ^ 17) +
        (schedOps k).countP fP * (23 * 10 ^ 17) +
        (schedOps k).countP fD * 0 ≤ 198 * 10 ^ 18 := by
      dsimp only [fL, fP, fD]; clear * - hk29 hk33; interval_cases k <;> decide
    have h1L : (schedOps k).countP (fun | .lll _ _ => true | _ => false) = (schedOps k).countP fL :=
      congrArg (fun p => (schedOps k).countP p) (funext fun x => by cases x <;> rfl)
    have h1P : (schedOps k).countP (fun | .primalSvp _ _ => true | _ => false) = (schedOps k).countP fP :=
      congrArg (fun p => (schedOps k).countP p) (funext fun x => by cases x <;> rfl)
    have h1D : (schedOps k).countP (fun | .dualSvp _ _ => true | _ => false) = (schedOps k).countP fD :=
      congrArg (fun p => (schedOps k).countP p) (funext fun x => by cases x <;> rfl)
    have hexec : cAepsExec k 30 ≤ 32 + (2 + 198 * 10 ^ 18) := by
      simp only [cAepsExec, ite_eq_right hlt29]
      have hops' : cAepsOps k 30 (schedOps k) ≤ 2 +
          (schedOps k).countP fL * (46 * 10 ^ 17) +
          (schedOps k).countP fP * (23 * 10 ^ 17) +
          (schedOps k).countP fD * 0 := by
        simpa only [h1L, h1P, h1D] using hops
      omega
    omega

/-- Construct `AepsStepContract ctx` from `aeps_dispatch_op` plus the three per-opcode
handlers at `lbl_aeps_do_lll`, `lbl_aeps_do_primal`, and `lbl_aeps_do_dual`. -/
theorem aeps_step_contract_of_handlers {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hptr_ok : ∀ ptr, ptr + 8 ≤ MEMORY_BYTES ∧ ptr % 8 = 0 ∧
      regions.permits image ptr 8 false = true → ptr + 8 ≤ 2 ^ 64)
    (hlll : ∀ (s : State) (a c ptr rem : Nat),
      a < c → c ≤ k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_do_lll) →
      AepsInv ctx s →
      rdW s (sb + 264) = BitVec.ofNat 64 a →
      rdW s (sb + 272) = BitVec.ofNat 64 c →
      rdW s (sb + 288) = BitVec.ofNat 64 (ptr + 8) →
      rdW s (sb + 296) = BitVec.ofNat 64 rem →
      ∃ sf : State,
        GuardedRunsLe regions s sf (7 + cBlockLLL k L) (7 + cBlockLLL k L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
        AepsInv ctx sf ∧
        rdW sf (sb + 288) = BitVec.ofNat 64 (ptr + 8) ∧
        rdW sf (sb + 296) = BitVec.ofNat 64 rem ∧
        OpSpec k hermiteR (.lll a c) (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ)
    (hprimal : ∀ (s : State) (a c ptr rem : Nat),
      a < c → c ≤ k → c - a ≤ 16 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_do_primal) →
      AepsInv ctx s →
      rdW s (sb + 264) = BitVec.ofNat 64 a →
      rdW s (sb + 272) = BitVec.ofNat 64 c →
      rdW s (sb + 288) = BitVec.ofNat 64 (ptr + 8) →
      rdW s (sb + 296) = BitVec.ofNat 64 rem →
      ∃ sf : State,
        GuardedRunsLe regions s sf
          (15 + cBlllBareiss k L + (cPrimalBlockEnum (c - a) L + 16) +
            cPrimalEuclid k (c - a) + cBlllBareiss k L + cSrRow k L)
          (15 + cBlllBareiss k L + (cPrimalBlockEnum (c - a) L + 16) +
            cPrimalEuclid k (c - a) + cBlllBareiss k L + cSrRow k L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
        AepsInv ctx sf ∧
        rdW sf (sb + 288) = BitVec.ofNat 64 (ptr + 8) ∧
        rdW sf (sb + 296) = BitVec.ofNat 64 rem ∧
        OpSpec k hermiteR (.primalSvp a c) (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ)
    (hdual : ∀ (s : State) (a c ptr rem : Nat),
      a < c → c ≤ k → c - a ≤ 16 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_do_dual) →
      AepsInv ctx s →
      rdW s (sb + 264) = BitVec.ofNat 64 a →
      rdW s (sb + 272) = BitVec.ofNat 64 c →
      rdW s (sb + 288) = BitVec.ofNat 64 (ptr + 8) →
      rdW s (sb + 296) = BitVec.ofNat 64 rem →
      False) :
    (∀ s op ptr rem,
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) →
      AepsInv ctx s →
      rdW s (sb + 288) = BitVec.ofNat 64 ptr →
      rdW s (sb + 296) = BitVec.ofNat 64 (rem + 1) →
      rem + 1 < 2 ^ 64 →
      (ptr + 8 ≤ MEMORY_BYTES ∧ ptr % 8 = 0 ∧ regions.permits image ptr 8 false = true) →
      (∃ w : Nat, w < 2 ^ 24 ∧ rdW s ptr = BitVec.ofNat 64 w ∧ decodeOp w = op ∧
        (w / 256) % 256 = (match op with | .lll a _ => a | .primalSvp a _ => a | .dualSvp a _ => a) ∧
        w % 256 = (match op with | .lll _ c => c | .primalSvp _ c => c | .dualSvp _ c => c)) →
      (match op with | .lll a c => a < c ∧ c ≤ k | .primalSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16 | .dualSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (cAepsOp k L op) (cAepsOp k L op) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
        AepsInv ctx sf ∧
        rdW sf (sb + 288) = BitVec.ofNat 64 (ptr + 8) ∧
        rdW sf (sb + 296) = BitVec.ofNat 64 rem ∧
        OpSpec k hermiteR op (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ) := by
  intro s op ptr rem hpc hinv h288 h296 hrem_lt hpok ⟨w, hw_lt, hw, hdec, ha_eq, hc_eq⟩ hwf
  obtain ⟨s1, cy1, r1, hcy1, hpc1, hreg1, hmem1, h288_1, h296_1, h264_1, h272_1⟩ :=
    aeps_dispatch_op ctx hpok (hptr_ok ptr hpok) hw_lt hrem_lt hpc hinv.2.2.2.2.1 h288 h296 hw
  have hmem1_mod : MemExcept s s1 (AepsMod bBase mBase nBase eBase euBuf k L sb tb) :=
    hmem1.mono fun a ha => by
      rcases ha with rfl|rfl|rfl|rfl <;>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))
  have hB1 : readB s1 bBase k = readB s bBase k := by
    funext r c
    have hle := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt
    change (rdW s1 (bAddr bBase k r.val c.val)).toInt = (rdW s (bAddr bBase k r.val c.val)).toInt
    have hh_lt := ctx.hhdr.lt_pow64
    exact congrArg BitVec.toInt (hmem1 (bAddr bBase k r.val c.val) (by have := ctx.hb.lt_pow64; omega) (by
      rcases ctx.hb_hdr with h|h <;> omega))
  have hinv1 : AepsInv ctx s1 := by
    have hh_lt := ctx.hhdr.lt_pow64
    have hL30 := ctx.hL30
    have hhdr_keep : ∀ off, off ∈ ([280, 368] : List Nat) → rdW s1 (sb + off) = rdW s (sb + off) :=
      fun off hoff => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl|rfl <;> exact hmem1 _ (by omega) (by omega)
    have htb_keep : ∀ l, l < 31 * L → rdW s1 (tb + 8 * l) = rdW s (tb + 8 * l) :=
      fun l hl => hmem1 (tb + 8 * l) (by have := ctx.htb.lt_pow64; omega) (by
        rcases ctx.htb_hdr with h|h <;> omega)
    exact ⟨(hreg1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1,
      (hreg1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1,
      (hreg1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1,
      (hreg1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1,
      (hreg1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1,
      (hreg1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1,
      (hreg1 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1,
      (hreg1 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1,
      (hreg1 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1,
      (hreg1 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1,
      (hreg1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
      (hhdr_keep 280 (by simp)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.1,
      (hhdr_keep 368 (by simp)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (getS_congr fun l hl => by rw [show tb + 28 * (8 * L) + 8 * l = tb + 8 * (28 * L + l) by ring]; exact htb_keep (28 * L + l) (by omega)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (getS_congr fun l hl => by rw [show tb + 28 * (8 * L) + 8 * l = tb + 8 * (28 * L + l) by ring]; exact htb_keep (28 * L + l) (by omega)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (getS_congr fun l hl => by rw [show tb + 30 * (8 * L) + 8 * l = tb + 8 * (30 * L + l) by ring]; exact htb_keep (30 * L + l) (by omega)).trans hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun off ho => (hmem1 (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega) (by
        have := ctx.hdata_disj (sb + 296) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))); omega)).trans (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho),
      hB1 ▸ hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hB1 ▸ hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hB1 ▸ hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  subst hdec
  cases hd : decodeOp w with
  | lll a c =>
    rw [hd] at hpc1 ha_eq hc_eq hwf
    obtain ⟨sf, r2, hpcf, hreg2, hmem2, hinvf, h288f, h296f, hopf⟩ :=
      hlll s1 a c ptr rem hwf.1 hwf.2 hpc1 hinv1 (by rwa [ha_eq] at h264_1) (by rwa [hc_eq] at h272_1) h288_1 h296_1
    have hcy : cy1 + (7 + cBlockLLL k L) ≤ cAepsOp k L (.lll a c) := by
      simp only [cAepsOp]; omega
    exact ⟨sf, (r1.thenDo r2).mono (by omega) (by omega), hpcf,
      fun r hr h1 => (hreg2 r hr h1).trans (hreg1 r hr h1),
      hmem1_mod.trans hmem2, hinvf, h288f, h296f, by rwa [hB1] at hopf⟩
  | primalSvp a c =>
    rw [hd] at hpc1 ha_eq hc_eq hwf
    obtain ⟨sf, r2, hpcf, hreg2, hmem2, hinvf, h288f, h296f, hopf⟩ :=
      hprimal s1 a c ptr rem hwf.1 hwf.2.1 hwf.2.2 hpc1 hinv1 (by rwa [ha_eq] at h264_1) (by rwa [hc_eq] at h272_1) h288_1 h296_1
    exact ⟨sf, (r1.thenDo r2).mono (by simp only [cAepsOp]; omega) (by simp only [cAepsOp]; omega), hpcf,
      fun r hr h1 => (hreg2 r hr h1).trans (hreg1 r hr h1),
      hmem1_mod.trans hmem2, hinvf, h288f, h296f, by rwa [hB1] at hopf⟩
  | dualSvp a c =>
    rw [hd] at hpc1 ha_eq hc_eq hwf
    exact (hdual s1 a c ptr rem hwf.1 hwf.2.1 hwf.2.2 hpc1 hinv1 (by rwa [ha_eq] at h264_1) (by rwa [hc_eq] at h272_1) h288_1 h296_1).elim

/-! ## 12. Phased Loop (`AepsPhasedStepContract`, `aeps_sched_loop_phased`) -/

/-- Suffix-indexed phased step contract for `aeps_exec` (`ops29..ops33`):
threads a schedule-phase invariant `PhaseInv : List AepsOp → State → Prop` across
every opcode of `schedOps k`. -/
def AepsPhasedStepContract {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (PhaseInv : List AepsOp → State → Prop) : Prop :=
  ∀ (s : State) (op : AepsOp) (rest : List AepsOp) (ptr : Nat),
    s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) →
    AepsInv ctx s →
    PhaseInv (op :: rest) s →
    rdW s (sb + 288) = BitVec.ofNat 64 ptr →
    rdW s (sb + 296) = BitVec.ofNat 64 (rest.length + 1) →
    rest.length + 1 < 2 ^ 64 →
    (ptr + 8 ≤ MEMORY_BYTES ∧ ptr % 8 = 0 ∧ regions.permits image ptr 8 false = true) →
    (∃ w : Nat, w < 2 ^ 24 ∧ rdW s ptr = BitVec.ofNat 64 w ∧ decodeOp w = op ∧
      (w / 256) % 256 = (match op with | .lll a _ => a | .primalSvp a _ => a | .dualSvp a _ => a) ∧
      w % 256 = (match op with | .lll _ c => c | .primalSvp _ c => c | .dualSvp _ c => c)) →
    (match op with | .lll a c => a < c ∧ c ≤ k | .primalSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16 | .dualSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16) →
    ∃ sf : State,
      GuardedRunsLe regions s sf (cAepsOp k L op) (cAepsOp k L op) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
      AepsInv ctx sf ∧
      PhaseInv rest sf ∧
      rdW sf (sb + 288) = BitVec.ofNat 64 (ptr + 8) ∧
      rdW sf (sb + 296) = BitVec.ofNat 64 rest.length ∧
      OpSpec k hermiteR op (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ

/-- Phased induction over `ops` executing the `aeps_lp` loop (`2756..2787 → 2788`). -/
theorem aeps_sched_loop_phased {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (PhaseInv : List AepsOp → State → Prop)
    (hstep : AepsPhasedStepContract ctx PhaseInv) :
    ∀ (ops : List AepsOp) (ptr : Nat) (s : State),
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) →
      AepsInv ctx s →
      PhaseInv ops s →
      rdW s (sb + 288) = BitVec.ofNat 64 ptr →
      rdW s (sb + 296) = BitVec.ofNat 64 ops.length →
      ops.length < 2 ^ 64 →
      (∀ i (hi : i < ops.length),
        ((ptr + 8 * i) + 8 ≤ MEMORY_BYTES ∧ (ptr + 8 * i) % 8 = 0 ∧
          regions.permits image (ptr + 8 * i) 8 false = true) ∧
        ¬AepsMod bBase mBase nBase eBase euBuf k L sb tb (ptr + 8 * i) ∧
        ∃ w : Nat, w < 2 ^ 24 ∧ rdW s (ptr + 8 * i) = BitVec.ofNat 64 w ∧ decodeOp w = ops[i] ∧
          (w / 256) % 256 = (match ops[i] with | .lll a _ => a | .primalSvp a _ => a | .dualSvp a _ => a) ∧
          w % 256 = (match ops[i] with | .lll _ c => c | .primalSvp _ c => c | .dualSvp _ c => c)) →
      (∀ op ∈ ops, match op with
        | .lll a c => a < c ∧ c ≤ k
        | .primalSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16
        | .dualSvp a c => a < c ∧ c ≤ k ∧ c - a ≤ 16) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (cAepsOps k L ops) (cAepsOps k L ops) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_ret) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
        AepsInv ctx sf ∧
        ExecOps k hermiteR ops (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ := by
  have hh_lt := ctx.hhdr.lt_pow64
  have h296r := ctx.hhdr.slot (off := 37) (by decide)
  intro ops
  induction ops with
  | nil =>
    intro ptr s hpc hinv _ _ hrem _ _ _
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 2756) (addr := sb + 296) (by omega) hpc dec_2756
      (by rw [hinv.2.2.2.2.1, show (296 : BitVec 12) = BitVec.ofNat 12 296 from rfl, bv64_add_sext12_nat (off := 296) (by decide)]) h296r.1 h296r.2.1 h296r.2.2.2 (by decide)
    obtain ⟨sf, r2, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := s1) (idx := 2757) (target := 2788) (by omega) hpc1 dec_2757 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, show rdW s _ = 0#64 from hrem, getReg_x0]; simp only [beq_self_eq_true, ite_true, hpc1]
          rw [show (124 : BitVec 13) = BitVec.ofNat 13 124 from rfl]
          exact congrArg s1.setPC (pc_branch_fwd (idx := 2757) (target := 2788) (off := 124) (by decide) (by decide)))
    have hm_all : sf.mem = s.mem := hmf.trans hm1
    have hcs : ∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r := fun r hr h1 =>
      (hrf r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    refine ⟨sf, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by simp [cAepsOps]) (by simp [cAepsOps]),
      hpcf, hcs, MemExcept.of_mem_eq hm_all _,
      ⟨(hcs .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1,
       (hcs .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1,
       (hcs .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1,
       (hcs .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1,
       (hcs .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1,
       (hcs .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1,
       (hcs .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1,
       (hcs .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1,
       (hcs .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1,
       (hcs .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1,
       (hcs .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
       by simp [rdW, MachineState.getMem, hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.1,
       by simp [rdW, MachineState.getMem, hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [getS_of_mem_eq hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [getS_of_mem_eq hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [getS_of_mem_eq hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       fun off ho => by simp [rdW, MachineState.getMem, hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho,
       by rw [readB_of_mem_eq hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [readB_of_mem_eq hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [readB_of_mem_eq hm_all]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
      by
        rw [readB_of_mem_eq hm_all]
        exact ExecOps.nil _⟩
  | cons op rest ih =>
    intro ptr s hpc hinv hphase hptr hrem hlen_lt hwords hwf
    obtain ⟨hpok0, _, hw0⟩ := hwords 0 (by simp)
    obtain ⟨s1, r1, hpc1, hreg1, hmem1, hinv1, hphase1, h288_1, h296_1, hop_spec⟩ :=
      hstep s op rest ptr hpc hinv hphase hptr
        (by simpa using hrem)
        (by simp at hlen_lt; omega)
        (by simpa using hpok0)
        (by simpa using hw0)
        (hwf op (by simp))
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hinvf, hrest_spec⟩ :=
      ih (ptr + 8) s1 hpc1 hinv1 hphase1 h288_1 h296_1 (by simp at hlen_lt; omega)
        (fun i hi => by
          obtain ⟨hpoki, hnotmod, wi, hwlt, hwi, hdi, hae, hce⟩ := hwords (i + 1) (by simp; omega)
          have heq : ptr + 8 + 8 * i = ptr + 8 * (i + 1) := by ring
          refine ⟨by rwa [heq], by rwa [heq], wi, hwlt, ?_, hdi, hae, hce⟩
          rw [heq, hmem1 _ (by have := hpoki.1; unfold MEMORY_BYTES at this; omega) hnotmod]
          exact hwi)
        (fun op' hm => hwf op' (by simp [hm]))
    exact ⟨sf, (r1.thenDo rf).mono (by simp [cAepsOps]) (by simp [cAepsOps]),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hreg1 r hr h1),
      hmem1.trans hmemf, hinvf, ExecOps.cons hop_spec hrest_spec⟩

/-! ## 14. Phased Top-Level Execution (`run_aeps_exec_phased`, `run_dim33_of_init_phased`) -/

/-- Phased version of `run_aeps_exec` (`2719..2789`): threads a suffix-indexed schedule
invariant `PhaseInv : List AepsOp → State → Prop` through `aeps_sched_loop_phased` for
`29 ≤ k ≤ 33`, and uses the unconditional `aeps_small_path` for `2 ≤ k ≤ 28`. -/
theorem run_aeps_exec_phased {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase ret : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (PhaseInv : List AepsOp → State → Prop)
    (hphase0 : ∀ s0 : State, 29 ≤ k → AepsInv ctx s0 →
      (∀ r (hr : r < k), rowSqQ (readB s0 bBase k) r hr ≤ (33 : ℚ) * (2 : ℚ) ^ 50) →
      PhaseInv (schedOps k) s0)
    (hstep : AepsPhasedStepContract ctx PhaseInv)
    (hret : 4096 + 4 * ret < 2 ^ 64) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_exec))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 eBase)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (hx25 : s.getReg .x25 = 99#64)
    (hx26 : s.getReg .x26 = 100#64)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (8 * k))
    (hzero : getS s (tb + 28 * (8 * L)) L = 0)
    (hzero2 : getS s (tb + 28 * (8 * L)) (2 * L) = 0)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hdata : ∀ off, off + 7 < dataLen → rdW s (dataBase + off) = image.dataWord off)
    (hdet0 : (Matrix.of (readB s bBase k)).det ≠ 0)
    (hgs0 : ∀ t (ht : t < k), gsSqQ (readB s bBase k) t ht ≤ (2 : ℚ) ^ 59)
    (hbd0 : BlllBdBounds (readB s bBase k))
    (hrows0 : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (33 : ℚ) * (2 : ℚ) ^ 50) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cAepsExec k L) (cAepsExec k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun a => AepsMod bBase mBase nBase eBase euBuf k L sb tb a ∨ a = sb + 256) ∧
      (Matrix.of (readB sf bBase k)).det ≠ 0 ∧
      (∀ r (hr : r < k), rowSqQ (readB sf bBase k) r hr ≤ (2 : ℚ) ^ 108) ∧
      ExecOps k hermiteR (if k < 29 then compile false 0 k (treeSmall k) else schedOps k)
        (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ := by
  have hk2 := ctx.hk2; have hk33 := ctx.hk33
  have hh_lt := ctx.hhdr.lt_pow64
  have hrows0_65 : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 65 := fun r hr =>
    (hrows0 r hr).trans (by norm_num)
  have hrows0_108 : ∀ r (hr : r < k), rowSqQ (readB s bBase k) r hr ≤ (2 : ℚ) ^ 108 := fun r hr =>
    (hrows0 r hr).trans (by norm_num)
  obtain ⟨s1, r1, hpc1, hreg1, hmem1, h256_1, h280_1, h368_1⟩ :=
    aeps_prologue ctx hpc hra hx8 hx18 hx21 hx24
  have hcs1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr h1 =>
    hreg1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)
  have hB1 : readB s1 bBase k = readB s bBase k := by
    funext r c
    have hdisj := ctx.hb_hdr
    have hle := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt
    change (rdW s1 _).toInt = (rdW s _).toInt
    rw [hmem1 _ (by have := ctx.hb.lt_pow64; omega) (by rcases hdisj with h|h <;> omega)]
  have hinv1 : AepsInv ctx s1 :=
    ⟨(hcs1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hx8,
     (hcs1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hx9,
     (hcs1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hx18,
     (hcs1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hx19,
     (hcs1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hx21,
     (hcs1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hx22,
     (hcs1 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hx23,
     (hcs1 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hx24,
     (hcs1 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hx25,
     (hcs1 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hx26,
     (hcs1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hx27,
     h280_1, h368_1,
     (getS_congr fun l hl => hmem1 _ (by have := ctx.htb.lt_pow64; have := ctx.hL30; omega)
       (by have := ctx.hL30; rcases ctx.htb_hdr with h|h <;> omega)).trans hzero,
     (getS_congr fun l hl => hmem1 _ (by have := ctx.htb.lt_pow64; have := ctx.hL30; omega)
       (by have := ctx.hL30; rcases ctx.htb_hdr with h|h <;> omega)).trans hzero2,
     (getS_congr fun l hl => hmem1 _ (by have := ctx.htb.lt_pow64; have := ctx.hL30; omega)
       (by have := ctx.hL30; rcases ctx.htb_hdr with h|h <;> omega)).trans htone,
     fun off ho => (hmem1 _ (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega)
       (by have := ctx.hdata_disj (sb + 368) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))); omega)).trans (hdata off ho),
     hB1 ▸ hdet0, hB1 ▸ hgs0, ⟨hB1 ▸ hbd0, hB1 ▸ hrows0_108⟩⟩
  have hmem1_mod : MemExcept s s1 (fun a => AepsMod bBase mBase nBase eBase euBuf k L sb tb a ∨ a = sb + 256) :=
    hmem1.mono fun a ha => by
      rcases ha with rfl|rfl|rfl
      · exact Or.inr rfl
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))))))
  by_cases hlt29 : k < 29
  · obtain ⟨s2, r2, hpc2, hreg2, hmem2, hinv2, h256_2, hexec2⟩ :=
      aeps_small_path ctx hlt29 hpc1 hinv1 h256_1 (fun r hr => by rw [hB1]; exact hrows0_65 r hr)
    obtain ⟨sf, r3, hpcf, hmf, hreg3⟩ := aeps_ret ctx.hhdr hret hpc2 hinv2.2.2.2.2.1 h256_2
    have hm_sf : sf.mem = s2.mem := hmf
    have hB_sf : readB sf bBase k = readB s2 bBase k := readB_of_mem_eq hm_sf
    refine ⟨sf, ((r1.thenDo r2).thenDo r3).mono (by simp [cAepsExec, hlt29]; omega) (by simp [cAepsExec, hlt29]; omega),
      hpcf,
      fun r hr h1 => (hreg3 r h1).trans ((hreg2 r hr h1).trans (hcs1 r hr h1)),
      hmem1_mod.trans ((hmem2.mono fun _ h => Or.inl h).trans (MemExcept.of_mem_eq hm_sf _)),
      by rw [hB_sf]; exact hinv2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hB_sf]; exact hinv2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      by rw [ite_eq_left hlt29, hB_sf, ← hB1]; exact hexec2⟩
  · have hk29 : 29 ≤ k := by omega
    have hge29_bv : (BitVec.ofNat 64 k).slt (signExtend12 (29 : BitVec 12)) = false := by
      rw [show signExtend12 (29 : BitVec 12) = BitVec.ofNat 64 29 by decide, bv64_slt_of_lt (by omega) (by omega)]
      exact decide_eq_false (by omega)
    obtain ⟨t1, rt1, hpct1, hmt1, hx5_t1, hrt1⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 2730) (rd := .x5) (val := 0#64) (by omega) hpc1 dec_2730 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hinv1.1, hge29_bv]; rfl) (by decide)
    obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ := step_br_ex (regions := regions) (s := t1) (idx := 2731) (target := lbl_aeps_table) (by omega) hpct1 dec_2731 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_t1, getReg_x0]; simp only [beq_self_eq_true, ite_true, hpct1]
          rw [show (56 : BitVec 13) = BitVec.ofNat 13 56 from rfl]
          exact congrArg t1.setPC (pc_branch_fwd (idx := 2731) (target := lbl_aeps_table) (off := 56) (by decide) (by decide)))
    have hmt2_s1 : t2.mem = s1.mem := hmt2.trans hmt1
    have hinv_t2 : AepsInv ctx t2 :=
      ⟨(hrt2 .x8).trans ((hrt1 .x8 (by decide)).trans hinv1.1),
       (hrt2 .x9).trans ((hrt1 .x9 (by decide)).trans hinv1.2.1),
       (hrt2 .x18).trans ((hrt1 .x18 (by decide)).trans hinv1.2.2.1),
       (hrt2 .x19).trans ((hrt1 .x19 (by decide)).trans hinv1.2.2.2.1),
       (hrt2 .x21).trans ((hrt1 .x21 (by decide)).trans hinv1.2.2.2.2.1),
       (hrt2 .x22).trans ((hrt1 .x22 (by decide)).trans hinv1.2.2.2.2.2.1),
       (hrt2 .x23).trans ((hrt1 .x23 (by decide)).trans hinv1.2.2.2.2.2.2.1),
       (hrt2 .x24).trans ((hrt1 .x24 (by decide)).trans hinv1.2.2.2.2.2.2.2.1),
       (hrt2 .x25).trans ((hrt1 .x25 (by decide)).trans hinv1.2.2.2.2.2.2.2.2.1),
       (hrt2 .x26).trans ((hrt1 .x26 (by decide)).trans hinv1.2.2.2.2.2.2.2.2.2.1),
       (hrt2 .x27).trans ((hrt1 .x27 (by decide)).trans hinv1.2.2.2.2.2.2.2.2.2.2.1),
       by simp [rdW, MachineState.getMem, hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.1,
       by simp [rdW, MachineState.getMem, hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [getS_of_mem_eq hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [getS_of_mem_eq hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [getS_of_mem_eq hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       fun off ho => by simp [rdW, MachineState.getMem, hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho,
       by rw [readB_of_mem_eq hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [readB_of_mem_eq hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [readB_of_mem_eq hmt2_s1]; exact hinv1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    obtain ⟨t3, rt3, hpct3, hregt3, hmemt3, h288_3, h296_3⟩ := aeps_sched_init ctx hk29 hpct2 hinv_t2
    have hBt3_s : readB t3 bBase k = readB s bBase k := by
      funext r c; have hle := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt
      change (rdW t3 _).toInt = (rdW s _).toInt
      rw [hmemt3 _ (by have := ctx.hb.lt_pow64; omega) (by rcases ctx.hb_hdr with h|h <;> omega)]
      simp [rdW, MachineState.getMem, hmt2_s1]
      exact congrFun (congrFun hB1 r) c
    have hinv_t3 : AepsInv ctx t3 :=
      ⟨(hregt3 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.1,
       (hregt3 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.1,
       (hregt3 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.1,
       (hregt3 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.1,
       (hregt3 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.1,
       (hregt3 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.2.1,
       (hregt3 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.2.2.1,
       (hregt3 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.2.2.2.1,
       (hregt3 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.2.2.2.2.1,
       (hregt3 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.2.2.2.2.2.1,
       (hregt3 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv_t2.2.2.2.2.2.2.2.2.2.2.1,
       (hmemt3 _ (by omega) (by omega)).trans hinv_t2.2.2.2.2.2.2.2.2.2.2.2.1,
       (hmemt3 _ (by omega) (by omega)).trans hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (getS_congr fun l hl => hmemt3 _ (by have := ctx.htb.lt_pow64; have := ctx.hL30; omega)
         (by have := ctx.hL30; rcases ctx.htb_hdr with h|h <;> omega)).trans hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (getS_congr fun l hl => hmemt3 _ (by have := ctx.htb.lt_pow64; have := ctx.hL30; omega)
         (by have := ctx.hL30; rcases ctx.htb_hdr with h|h <;> omega)).trans hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       (getS_congr fun l hl => hmemt3 _ (by have := ctx.htb.lt_pow64; have := ctx.hL30; omega)
         (by have := ctx.hL30; rcases ctx.htb_hdr with h|h <;> omega)).trans hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       fun off ho => (hmemt3 _ (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega)
         (by have := ctx.hdata_disj (sb + 288) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))); have := ctx.hdata_disj (sb + 296) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))))); omega)).trans (hinv_t2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho),
       hBt3_s ▸ hdet0, hBt3_s ▸ hgs0, ⟨hBt3_s ▸ hbd0, hBt3_s ▸ hrows0_108⟩⟩
    have hphase_t3 : PhaseInv (schedOps k) t3 :=
      hphase0 t3 hk29 hinv_t3 (fun r hr => by rw [hBt3_s]; exact hrows0 r hr)
    have hlen_eq : (schedOps k).length = (schedHdr k).2 := schedOps_len_eq k hk29 hk33
    have hwf_ops := schedOps_wf k hk29 hk33
    have hwords_t3 : ∀ i (hi : i < (schedOps k).length),
        ((dataBase + 8 * (schedHdr k).1 + 8 * i) + 8 ≤ MEMORY_BYTES ∧
          (dataBase + 8 * (schedHdr k).1 + 8 * i) % 8 = 0 ∧
          regions.permits image (dataBase + 8 * (schedHdr k).1 + 8 * i) 8 false = true) ∧
        ¬AepsMod bBase mBase nBase eBase euBuf k L sb tb (dataBase + 8 * (schedHdr k).1 + 8 * i) ∧
        ∃ w : Nat, w < 2 ^ 24 ∧ rdW t3 (dataBase + 8 * (schedHdr k).1 + 8 * i) = BitVec.ofNat 64 w ∧
          decodeOp w = (schedOps k)[i] ∧
          (w / 256) % 256 = (match (schedOps k)[i] with | .lll a _ => a | .primalSvp a _ => a | .dualSvp a _ => a) ∧
          w % 256 = (match (schedOps k)[i] with | .lll _ c => c | .primalSvp _ c => c | .dualSvp _ c => c) := by
      intro i hi
      have hmap := data_ops_eq_sched k hk29 hk33
      have hi2 : i < (schedHdr k).2 := by rwa [← hlen_eq]
      have h_off : 8 * ((schedHdr k).1 + i) + 7 < dataLen := schedHdr_off_lt k hk29 hk33 i hi2
      have heq : dataBase + 8 * (schedHdr k).1 + 8 * i = dataBase + 8 * ((schedHdr k).1 + i) := by ring
      have hwd_ok := ctx.hdata_ok.word (show (schedHdr k).1 + i < dataLen / 8 by unfold dataLen at h_off ⊢; omega)
      have hdec : decodeOp (image.dataWord (8 * ((schedHdr k).1 + i))).toNat = (schedOps k)[i] := by
        have hget := congrArg (fun l => l[i]?) hmap
        simp [hi2, hi] at hget
        exact hget
      refine ⟨by rwa [heq],
        fun hmod => by have := ctx.hdata_disj _ hmod; omega,
        (image.dataWord (8 * ((schedHdr k).1 + i))).toNat,
        data_ops_lt_pow24 k hk29 hk33 i (List.mem_range.mpr hi2),
        by rw [heq, hinv_t3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ h_off, BitVec.ofNat_toNat]; simp,
        hdec,
        by rw [← hdec]; exact decodeOp_a _,
        by rw [← hdec]; exact decodeOp_c _⟩
    obtain ⟨t4, rt4, hpct4, hregt4, hmemt4, hinvt4, hexec_t4⟩ :=
      aeps_sched_loop_phased ctx PhaseInv hstep (schedOps k) (dataBase + 8 * (schedHdr k).1) t3
        hpct3 hinv_t3 hphase_t3 h288_3 (by rwa [hlen_eq])
        (by have := (schedHdr_bounds k hk29 hk33).2; omega) hwords_t3 hwf_ops
    have h256_t4 : rdW t4 (sb + 256) = BitVec.ofNat 64 (4096 + 4 * ret) := by
      rw [hmemt4 (sb + 256) (by omega) (by
            rintro (h|h|h|h|h|h|h) <;> first
              | (rcases ctx.hb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.hm_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.hn_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.he_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.heu_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega)
              | (simp only [InRange] at h; omega)),
          hmemt3 (sb + 256) (by omega) (by omega),
          show rdW t2 (sb + 256) = rdW s1 (sb + 256) by simp [rdW, MachineState.getMem, hmt2_s1], h256_1]
    obtain ⟨sf, rret, hpcf, hmf, hregf⟩ := aeps_ret ctx.hhdr hret hpct4 hinvt4.2.2.2.2.1 h256_t4
    have hBsf_t4 : readB sf bBase k = readB t4 bBase k := readB_of_mem_eq hmf
    have r_all := ((((r1.thenDo (GuardedRunsLe.of_exact (rt1.thenDo rt2))).thenDo rt3).thenDo rt4).thenDo rret)
    exact ⟨sf, r_all.mono (by simp [cAepsExec, hlt29]; omega) (by simp [cAepsExec, hlt29, instructionCycles]; omega),
      hpcf,
      fun r hr h1 => (hregf r h1).trans ((hregt4 r hr h1).trans ((hregt3 r hr h1).trans
        ((hrt2 r).trans ((hrt1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hcs1 r hr h1))))),
      hmem1_mod.trans ((MemExcept.of_mem_eq hmt2_s1 _).trans ((hmemt3.mono fun a ha => by
        rcases ha with rfl|rfl <;> exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))))))).trans
        ((hmemt4.mono fun _ h => Or.inl h).trans (MemExcept.of_mem_eq hmf _)))),
      by rw [hBsf_t4]; exact hinvt4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hBsf_t4]; exact hinvt4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      by rw [ite_eq_right hlt29, hBsf_t4, ← hBt3_s]; exact hexec_t4⟩

/-- Phased top-level `dim-33` execution theorem (`0..72`): runs entry init, in-place
transpose, `run_aeps_exec_phased`, row-0 output copy, and `ECALL`. -/
theorem run_dim33_of_init_phased {regions : MemoryRegions}
    {inPtr outBase sb bBase tb eBase mBase nBase euBuf dataBase k L : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (hb_eq : bBase = inPtr + 8)
    (htb_eq : tb = sb + 512)
    (he_eq : eBase = tb + 48 * (8 * L))
    (hm_eq : mBase = eBase + (5 * k + 1) * (8 * L))
    (hout_ok : BufOk regions outBase k true)
    (hdisj_b_out : bBase + 8 * k ≤ outBase ∨ outBase + 8 * k ≤ bBase)
    (PhaseInv : List AepsOp → State → Prop)
    (hphase0 : ∀ s0 : State, 29 ≤ k → AepsInv ctx s0 →
      (∀ r (hr : r < k), rowSqQ (readB s0 bBase k) r hr ≤ (33 : ℚ) * (2 : ℚ) ^ 50) →
      PhaseInv (schedOps k) s0)
    (hstep : AepsPhasedStepContract ctx PhaseInv)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 inPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 k)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 sb)
    (hdata : ∀ off, off + 7 < dataLen → rdW s (dataBase + off) = image.dataWord off)
    (hdet0 : (Matrix.of (fun r c : Fin k => readB s bBase k c r)).det ≠ 0)
    (hgs0 : ∀ t (ht : t < k), gsSqQ (fun r c : Fin k => readB s bBase k c r) t ht ≤ (2 : ℚ) ^ 59)
    (hbd0 : BlllBdBounds (fun r c : Fin k => readB s bBase k c r))
    (hrows0 : ∀ r (hr : r < k), rowSqQ (fun r c : Fin k => readB s bBase k c r) r hr ≤ (33 : ℚ) * (2 : ℚ) ^ 50) :
    ∃ (sf : State) (cy : Nat) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions s sf cy cy ∧
      cy ≤ (39 + (3 + 6 * (2 * L)) + (3 + 6 * L)) + (2 + k * (5 + 17 * k)) + 3 +
        cAepsExec k L + (2 + 8 * k + 1) + 2 ∧
      fetch Gen.image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧
      sf.getReg .x10 = 0#64 ∧
      (Matrix.of Bf).det ≠ 0 ∧
      EntriesFit 63 (fun i j => Bf j i) ∧
      ExecOps k hermiteR (if k < 29 then compile false 0 k (treeSmall k) else schedOps k)
        (Matrix.of (fun r c => readB s bBase k c r))ᵀ (Matrix.of Bf)ᵀ ∧
      (∀ j : Nat, (hj : j < k) → (rdW sf (outBase + 8 * j)).toInt = Bf ⟨0, by omega⟩ ⟨j, hj⟩) := by
  have hk2 := ctx.hk2; have hk33 := ctx.hk33; have hL30 := ctx.hL30
  have hm_lt : mBase < 2 ^ 64 := by
    have := ctx.hm.lt_pow64
    have htri : 1 ≤ k * (k + 1) / 2 := by
      have : 2 ≤ k * (k + 1) := by nlinarith
      omega
    have hpos : 0 < k * (k + 1) / 2 * L := by nlinarith
    omega
  obtain ⟨s0, r0, hpc0, hmem0, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, htz, htz2, hto⟩ :=
    aeps_entry_init hL30 hk33 hb_eq htb_eq he_eq hm_eq ctx.htb hm_lt hpc hx10 hx11 hx12 hx15
  have hB0_s : readB s0 bBase k = readB s bBase k := by
    funext r c
    have hrc := bAddr_le_end_en (bBase := bBase) r.isLt c.isLt
    have hge : bBase ≤ bAddr bBase k r.val c.val := Nat.le_add_right _ _
    change (rdW s0 _).toInt = (rdW s _).toInt
    exact congrArg BitVec.toInt (hmem0 (bAddr bBase k r.val c.val) (by have := ctx.hb.lt_pow64; omega) (by
      rcases ctx.hb_tb with h|h <;> simp only [InRange] <;> omega))
  obtain ⟨s1, cy_tr, rtr, hcy_tr, hpc1, hreg1, hmem1, htr_eq⟩ :=
    aeps_transpose ctx.hb ctx.hk33 hpc0 h8 h19 h27
  have hB1_eq : readB s1 bBase k = fun r c => readB s bBase k c r := by
    funext r c; rw [htr_eq r c, hB0_s]
  obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_alu_ex (regions := regions) (s := s1) (idx := 53) (rd := .x5) (val := 1#64) (by omega) hpc1 dec_53 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0]; rfl) (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ := step_br_ex (regions := regions) (s := b1) (idx := 54) (target := lbl_k_ge2) (by omega) hpcb1 dec_54 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]; rw [(hrb1 .x8 (by decide)).trans ((hreg1 .x8 (by simp [IsCalleeSaved])).trans h8), hx5_b1]
        have hne : BitVec.ofNat 64 k ≠ 1#64 := by
          intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, ite_true, hpcb1]
        rw [show (24 : BitVec 13) = BitVec.ofNat 13 24 from rfl]
        exact congrArg b1.setPC (pc_branch_fwd (idx := 54) (target := lbl_k_ge2) (off := 24) (by decide) (by decide)))
  obtain ⟨e0, re0, hpce0, hme0, hx1_e0, hre0⟩ :=
    step_jal_ex (regions := regions) (s := b2) (idx := lbl_k_ge2) (target := lbl_aeps_exec)
      (by unfold lbl_k_ge2; omega) hpcb2 dec_60 (pc_jal_fwd (idx := lbl_k_ge2) (target := lbl_aeps_exec) (off := 10636) (by decide) (by decide)) (by decide)
  have hme0_s1 : e0.mem = s1.mem := hme0.trans (hmb2.trans hmb1)
  have hB0_eq : readB e0 bBase k = fun r c => readB s bBase k c r := by
    funext r c
    have h1 : readB e0 bBase k r c = readB s1 bBase k r c := by
      simp [readB, rdW, MachineState.getMem, hme0_s1]
    rw [h1, hB1_eq]
  have hreg_e0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → e0.getReg r = s0.getReg r := fun r hr h1 => by
    have hn : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide
    exact (hre0 r h1).trans ((hrb2 r).trans ((hrb1 r hn).trans (hreg1 r hr)))
  have hkeep_tb : ∀ l, l < 31 * L → rdW e0 (tb + 8 * l) = rdW s0 (tb + 8 * l) := fun l hl => by
    rw [show rdW e0 (tb + 8 * l) = rdW s1 (tb + 8 * l) by simp only [rdW, MachineState.getMem, hme0_s1]]
    have hmul : bBase + 8 * k * k = bBase + 8 * (k * k) := by ring
    have hL30 := ctx.hL30
    exact hmem1 (tb + 8 * l) (by have := ctx.htb.lt_pow64; omega) (by rintro ⟨hlo, hhi⟩; rcases ctx.hb_tb with h|h <;> omega)
  have hdata_e0 : ∀ off, off + 7 < dataLen → rdW e0 (dataBase + off) = image.dataWord off := fun off ho => by
    rw [show rdW e0 (dataBase + off) = rdW s1 (dataBase + off) by simp only [rdW, MachineState.getMem, hme0_s1],
        hmem1 (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega) (fun h => by
          have hmul : bBase + 8 * k * k = bBase + 8 * (k * k) := by ring
          have := ctx.hdata_disj (dataBase + off) (Or.inl (by simp only [InRange] at h ⊢; omega)); omega),
        hmem0 (dataBase + off) (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega) (by
          have := ctx.hdata_disj (tb + 31 * (8 * L)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp only [InRange]; omega, by simp only [InRange]; omega⟩)))))); simp only [InRange]; omega)]
    exact hdata off ho
  obtain ⟨e1, re1, hpce1, hrege1, _, hdet_e1, hrows_e1, hexec_e1⟩ :=
    run_aeps_exec_phased ctx PhaseInv hphase0 hstep
      (ret := 61) (by omega) hpce0 hx1_e0
      ((hreg_e0 .x8 (by simp [IsCalleeSaved]) (by decide)).trans h8)
      ((hreg_e0 .x9 (by simp [IsCalleeSaved]) (by decide)).trans h9)
      ((hreg_e0 .x18 (by simp [IsCalleeSaved]) (by decide)).trans h18)
      ((hreg_e0 .x19 (by simp [IsCalleeSaved]) (by decide)).trans h19)
      ((hreg_e0 .x21 (by simp [IsCalleeSaved]) (by decide)).trans h21)
      ((hreg_e0 .x22 (by simp [IsCalleeSaved]) (by decide)).trans h22)
      ((hreg_e0 .x23 (by simp [IsCalleeSaved]) (by decide)).trans h23)
      ((hreg_e0 .x24 (by simp [IsCalleeSaved]) (by decide)).trans h24)
      ((hreg_e0 .x25 (by simp [IsCalleeSaved]) (by decide)).trans h25)
      ((hreg_e0 .x26 (by simp [IsCalleeSaved]) (by decide)).trans h26)
      ((hreg_e0 .x27 (by simp [IsCalleeSaved]) (by decide)).trans h27)
      ((getS_congr fun l hl => by rw [show tb + 28 * (8 * L) + 8 * l = tb + 8 * (28 * L + l) by ring]; exact hkeep_tb (28 * L + l) (by omega)).trans htz)
      ((getS_congr fun l hl => by rw [show tb + 28 * (8 * L) + 8 * l = tb + 8 * (28 * L + l) by ring]; exact hkeep_tb (28 * L + l) (by omega)).trans htz2)
      ((getS_congr fun l hl => by rw [show tb + 30 * (8 * L) + 8 * l = tb + 8 * (30 * L + l) by ring]; exact hkeep_tb (30 * L + l) (by omega)).trans hto)
      hdata_e0
      (hB0_eq ▸ hdet0)
      (hB0_eq ▸ hgs0)
      (hB0_eq ▸ hbd0)
      (hB0_eq ▸ hrows0)
  obtain ⟨c1, rc1, hpcc1, hcopy_out⟩ :=
    aeps_copy_out (ctx.hb.sub (off := 0) (n := k) (by nlinarith)).toRead hout_ok hdisj_b_out (by omega) hpce1
      ((hrege1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans ((hreg_e0 .x8 (by simp [IsCalleeSaved]) (by decide)).trans h8))
      ((hrege1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans ((hreg_e0 .x19 (by simp [IsCalleeSaved]) (by decide)).trans h19))
      ((hrege1 .x20 (by simp [IsCalleeSaved]) (by decide)).trans ((hreg_e0 .x20 (by simp [IsCalleeSaved]) (by decide)).trans h20))
  obtain ⟨sf, rf, hfetch_f, hx5_f, hx10_f, hmsf⟩ := aeps_exit_ecall hpcc1
  exact ⟨sf, _, readB e1 bBase k,
    ((((r0.thenDo rtr).thenDo ((GuardedRunsLe.of_exact (rb1.thenDo (rb2.thenDo re0))).mono (st2 := 3) (cy2 := 3) (by omega) (by simp only [instructionCycles]; omega))).thenDo re1).thenDo rc1).thenDo rf,
    by omega, hfetch_f, hx5_f, hx10_f, hdet_e1,
    entriesFit_63_of_rowSqQ_le (readB e1 bBase k) hrows_e1,
    by rwa [hB0_eq] at hexec_e1,
    fun j hj => by
      rw [show rdW sf (outBase + 8 * j) = rdW c1 (outBase + 8 * j) by simp [rdW, MachineState.getMem, hmsf],
          hcopy_out j hj]
      simp [readB, bAddr]⟩

end HermiteSVP.Gen
