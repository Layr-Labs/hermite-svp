import Submission.Bkz.BkzEncode
import Submission.Bkz.BkzProgram
import Submission.ControlLoop64
import Submission.CellClear64Execution
import Submission.W4Math.W4BirthdayVCVio

/-!
# Wave-4 RV64IM Encoding Extension (`ECALL` / Shifts) & `executeRandomized` Combinators

1. Extends `BkzEncode.encodeInstr` to `w4EncodeInstr` adding `.ECALL` (`0x00000073#32`),
   `.SLL`, `.SRL`, `.SRA`, and `.SRAI`, with zero-`native_decide` exact decode proofs.
2. Bridges deterministic `execute` / `ControlLoop64.Cps` into `Riscv.executeRandomized`
   (`executeRandomized_of_cps`, `executeRandomized_of_det_success`), proves single-step `RAND64`
   (`executeRandomized_rand64`) and `HALT` (`executeRandomized_halt`), and provides the
   `ProbEq`-based compositional `RandCps` combinator (`RandCps.of_cps`, `RandCps.of_rand64`,
   `RandCps.bind`, `RandCps.finish_det_success`, `RandCps.withinResources_of_finish`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HermiteSVP.W4.Encode

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll
open HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Program
open HermiteSVP.W4.BirthdayVCVio
open OracleComp

/-! ## Section 1: Instruction Encoding Extension -/

def w4EncodeInstr : Instr → BitVec 32
  | .ECALL          => 0x00000073#32
  | .SLL rd rs1 rs2 => encR 0x00#7 rs2 rs1 1#3 rd 0x33#7
  | .SRL rd rs1 rs2 => encR 0x00#7 rs2 rs1 5#3 rd 0x33#7
  | .SRA rd rs1 rs2 => encR 0x20#7 rs2 rs1 5#3 rd 0x33#7
  | .SRAI rd rs1 sh => encShift 0x10#6 sh rs1 5#3 rd
  | i               => encodeInstr i

theorem decode_w4Encode_ecall :
    decodeInstruction (w4EncodeInstr .ECALL) = some (.base .ECALL) := rfl

private theorem extractLsb'_append_low {m n : Nat} (a : BitVec m) (b : BitVec n)
    (start len : Nat) (h : start + len ≤ n) :
    (a ++ b).extractLsb' start len = b.extractLsb' start len := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  have hlt : start + i < n := by omega
  simp [hlt]

private theorem extractLsb'_append_high {m n : Nat} (a : BitVec m) (b : BitVec n)
    (start len : Nat) (h : n ≤ start) :
    (a ++ b).extractLsb' start len = a.extractLsb' (start - n) len := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  have hge : ¬ (start + i < n) := by omega
  have hsub : start + i - n = (start - n) + i := by omega
  simp [hge, hsub]

private theorem extractLsb'_self {n : Nat} (a : BitVec n) : a.extractLsb' 0 n = a := by
  ext i hi; simp

private theorem w4_encR_fields (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    let w := encR f7 rs2 rs1 f3 rd op
    w.extractLsb' 0 7 = op ∧
    w.extractLsb' 7 5 = regBits rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 5 = regBits rs2 ∧
    w.extractLsb' 25 7 = f7 := by
  dsimp only [encR]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_self]

private theorem w4_encShift_fields (f6 shamt : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) :
    let w := encShift f6 shamt rs1 f3 rd
    w.extractLsb' 0 7 = 0x13#7 ∧
    w.extractLsb' 7 5 = regBits rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 6 = shamt ∧
    w.extractLsb' 26 6 = f6 := by
  dsimp only [encShift]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_low _ _ _ _ (by omega), extractLsb'_self]
  · rw [extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_append_high _ _ _ _ (by omega),
        extractLsb'_append_high _ _ _ _ (by omega), extractLsb'_self]

theorem decode_w4Encode_sll (rd rs1 rs2 : Reg) :
    decodeInstruction (w4EncodeInstr (.SLL rd rs1 rs2)) = some (.base (.SLL rd rs1 rs2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w4_encR_fields 0x00#7 rs2 rs1 1#3 rd 0x33#7
  simp [w4EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]

theorem decode_w4Encode_srl (rd rs1 rs2 : Reg) :
    decodeInstruction (w4EncodeInstr (.SRL rd rs1 rs2)) = some (.base (.SRL rd rs1 rs2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w4_encR_fields 0x00#7 rs2 rs1 5#3 rd 0x33#7
  simp [w4EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]

theorem decode_w4Encode_sra (rd rs1 rs2 : Reg) :
    decodeInstruction (w4EncodeInstr (.SRA rd rs1 rs2)) = some (.base (.SRA rd rs1 rs2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w4_encR_fields 0x20#7 rs2 rs1 5#3 rd 0x33#7
  simp [w4EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]

theorem decode_w4Encode_srai (rd rs1 : Reg) (sh : BitVec 6) :
    decodeInstruction (w4EncodeInstr (.SRAI rd rs1 sh)) = some (.base (.SRAI rd rs1 sh)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := w4_encShift_fields 0x10#6 sh rs1 5#3 rd
  simp [w4EncodeInstr, decodeInstruction, decode, h0, h1, h2, h3, h4, h5]

/-- Supported instructions for Wave-4 blocks (`BkzEncode.Encodable` + `ECALL` + shifts). -/
def W4Encodable : Instr → Prop
  | .ECALL          => True
  | .SLL _ _ _      => True
  | .SRL _ _ _      => True
  | .SRA _ _ _      => True
  | .SRAI _ _ _     => True
  | i               => HermiteSVP.Bkz.Encode.Encodable i

theorem decode_w4EncodeInstr {i : Instr} (h : W4Encodable i) :
    decodeInstruction (w4EncodeInstr i) = some (.base i) := by
  cases i with
  | ECALL => exact decode_w4Encode_ecall
  | SLL rd rs1 rs2 => exact decode_w4Encode_sll rd rs1 rs2
  | SRL rd rs1 rs2 => exact decode_w4Encode_srl rd rs1 rs2
  | SRA rd rs1 rs2 => exact decode_w4Encode_sra rd rs1 rs2
  | SRAI rd rs1 sh => exact decode_w4Encode_srai rd rs1 sh
  | _ => exact decode_encode _ h

/-! ## Section 2: Deterministic & `RAND64`/`HALT` Bridges into `executeRandomized` -/

/-- Universal lift from any deterministic `ControlLoop64.Cps` proof into `executeRandomized`. -/
theorem executeRandomized_of_cps {image : Image} {regions : Option MemoryRegions}
    {s t : State} {st cy fuel : Nat}
    (h : ControlLoop64.Cps image regions s t st cy) :
    executeRandomized image (st + fuel) s regions =
      (fun r => r.charge cy) <$> executeRandomized image fuel t regions := by
  have h0 := h 0
  simp only [Nat.add_zero, Riscv.execute, Riscv.Execution.charge] at h0
  exact executeRandomized_of_det_prefix image st fuel s t cy regions h0

/-- If deterministic `execute` terminates cleanly with `.success` (so it never executes `RAND64`),
then `executeRandomized` returns `pure` of the exact same execution result. -/
theorem executeRandomized_of_det_success (image : Image) (steps : Nat) (s sLast : State)
    (cy : Nat) (regions : Option MemoryRegions)
    (hdet : Riscv.execute image steps s regions = { exit := .success, state := sLast, cycles := cy }) :
    Riscv.executeRandomized image steps s regions =
      pure { exit := .success, state := sLast, cycles := cy } := by
  induction steps generalizing s cy with
  | zero =>
    simp only [Riscv.execute] at hdet
    cases hdet
  | succ k ih =>
    simp only [Riscv.execute, Riscv.executeRandomized] at hdet ⊢
    split at hdet
    · simp only [Riscv.fetchFault] at hdet
      split at hdet <;> simp at hdet
    · simp only [Riscv.haltResult] at hdet
      split at hdet
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [Riscv.Execution.mk.injEq] at hdet
        rcases hdet with ⟨_, rfl, rfl⟩
        simp [hcond.1, hcond.2]
      · simp at hdet
    · rename_i instr hne_ecall
      split at hdet
      · split at hdet
        · simp at hdet
        · rename_i next hord
          cases hrec : Riscv.execute image k next regions with
          | mk ex st cyc =>
            rw [hrec] at hdet
            simp only [Riscv.Execution.charge, Riscv.Execution.mk.injEq] at hdet
            rcases hdet with ⟨rfl, rfl, rfl⟩
            rw [ih next cyc hrec]
            simp [Riscv.Execution.charge]
      · simp at hdet

private theorem fetch_at_pcAt {image : Image} {idx : Nat} (hidx : idx < 2 ^ 18) {s : State}
    (hpc : s.pc = CellClear64.pcAt idx)
    (hcode : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL)) :
    Riscv.fetch image s = some (.base .ECALL) := by
  unfold Riscv.fetch
  have hpcNat : s.pc.toNat = 4096 + 4 * idx := by
    rw [hpc]; unfold CellClear64.pcAt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hpcNat]
  have hge : 4096 ≤ 4096 + 4 * idx := by omega
  have hmod : (4096 + 4 * idx) % 4 = 0 := by omega
  have hdiv : (4096 + 4 * idx - 4096) / 4 = idx := by omega
  simp only [hge, hmod, and_self, ↓reduceIte, hdiv]
  cases hc : image.code[idx]? with
  | none => rw [hc] at hcode; exact hcode
  | some w => rw [hc] at hcode; exact hcode

/-- Exact `RAND64` syscall execution (`x5 = 2`, `ECALL` at `pcAt idx`). -/
theorem executeRandomized_rand64 {image : Image} {regions : Option MemoryRegions}
    {idx fuel : Nat} (hidx : idx < 2 ^ 18) {s : State}
    (hpc : s.pc = CellClear64.pcAt idx)
    (hcode : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 2#64) :
    executeRandomized image (1 + fuel) s regions =
      (do
        let word ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
        let r ← executeRandomized image fuel
          ((s.setReg .x10 word).setPC (CellClear64.pcAt (idx + 1))) regions
        pure (r.charge 1)) := by
  rw [Nat.one_add]
  simp only [executeRandomized]
  rw [fetch_at_pcAt hidx hpc hcode]
  have hpc4 : s.pc + (4 : BitVec 64) = CellClear64.pcAt (idx + 1) := by
    rw [hpc]; unfold CellClear64.pcAt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h4 : (4 : BitVec 64).toNat = 4 := rfl
    rw [h4]; omega
  have h2 : s.getReg .x5 = (2 : BitVec 64) := hx5
  simp only [h2, ↓reduceIte]
  congr 1; funext word
  rw [hpc4]

/-- Exact `HALT` syscall execution (`x5 = 1`, `x10 = 0`, `ECALL` at `pcAt idx`). -/
theorem executeRandomized_halt {image : Image} {regions : Option MemoryRegions}
    {idx fuel : Nat} (hidx : idx < 2 ^ 18) {s : State}
    (hpc : s.pc = CellClear64.pcAt idx)
    (hcode : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 1#64) (hx10 : s.getReg .x10 = 0#64) :
    executeRandomized image (1 + fuel) s regions =
      pure { exit := .success, state := s, cycles := 1 } := by
  rw [Nat.one_add]
  simp only [executeRandomized]
  rw [fetch_at_pcAt hidx hpc hcode]
  simp [hx5, haltResult, hx10]

/-! ## Section 3: Distributional `ProbEq` & `RandCps` Combinator -/

/-- Distributional equality on `ProbComp α` (both `support` and every `prEvent` agree). -/
def ProbEq {α : Type} (mx my : ProbComp α) : Prop :=
  support mx = support my ∧ ∀ (P : α → Prop), Pr{let x ← mx}[P x] = Pr{let x ← my}[P x]

theorem ProbEq.refl {α : Type} (mx : ProbComp α) : ProbEq mx mx :=
  ⟨rfl, fun _ => rfl⟩

theorem ProbEq.symm {α : Type} {mx my : ProbComp α} (h : ProbEq mx my) : ProbEq my mx :=
  ⟨h.1.symm, fun P => (h.2 P).symm⟩

theorem ProbEq.trans {α : Type} {mx my mz : ProbComp α} (h1 : ProbEq mx my) (h2 : ProbEq my mz) :
    ProbEq mx mz :=
  ⟨h1.1.trans h2.1, fun P => (h1.2 P).trans (h2.2 P)⟩

theorem ProbEq.of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) : ProbEq mx my :=
  h ▸ ProbEq.refl mx

/-- Congruence for `ProbEq` under `>>=` requiring `ProbEq` only on `support mx`! -/
theorem ProbEq.bind_congr_right {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (h : ∀ x ∈ support mx, ProbEq (f x) (g x)) :
    ProbEq (mx >>= f) (mx >>= g) := by
  refine ⟨?_, ?_⟩
  · ext y
    simp only [support_bind, Set.mem_iUnion]
    refine exists_congr fun x => ?_
    constructor
    · rintro ⟨hx, hy⟩; exact ⟨hx, (h x hx).1 ▸ hy⟩
    · rintro ⟨hx, hy⟩; exact ⟨hx, (h x hx).1.symm ▸ hy⟩
  · intro P
    let _ : MeasurableSpace α := ⊤
    let _ : MeasurableSpace β := ⊤
    have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr_ae ?_
    exact evalDist.ae_of_forall_mem_support mx
      (fun x => Pr{let y ← f x}[P y] = Pr{let y ← g x}[P y])
      MeasurableSet.of_discrete
      (fun x hx => (h x hx).2 P)

theorem ProbEq.map {α β : Type} {mx my : ProbComp α} (f : α → β) (h : ProbEq mx my) :
    ProbEq (f <$> mx) (f <$> my) := by
  refine ⟨?_, ?_⟩
  · simp only [support_map, h.1]
  · intro P
    let _ : MeasurableSpace α := ⊤
    let _ : MeasurableSpace β := ⊤
    have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
        evalDist_map _ Measurable.of_discrete, evalDist_map _ Measurable.of_discrete,
        MeasureTheory.Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        MeasureTheory.Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    simpa [Set.preimage, prEvent_eq_evalDist_of_discrete] using h.2 (fun a => P (f a))

/-- A randomized block from state `s` to a distribution `comp` over `(state', steps', cycles')`,
uniformly bounded on `support comp` by `(stMax, cyMax)` and agreeing in `ProbEq` with
`executeRandomized` for all `totalSteps ≥ stMax`. -/
def RandCps (image : Image) (regions : Option MemoryRegions) (s : State)
    (comp : ProbComp (State × Nat × Nat)) (stMax cyMax : Nat) : Prop :=
  (∀ res ∈ support comp, res.2.1 ≤ stMax ∧ res.2.2 ≤ cyMax) ∧
  ∀ totalSteps, stMax ≤ totalSteps →
    ProbEq (executeRandomized image totalSteps s regions)
      (do
        let res ← comp
        let r ← executeRandomized image (totalSteps - res.2.1) res.1 regions
        pure (r.charge res.2.2))

theorem RandCps.of_cps {image : Image} {regions : Option MemoryRegions}
    {s t : State} {st cy : Nat} (h : ControlLoop64.Cps image regions s t st cy) :
    RandCps image regions s (pure (t, st, cy)) st cy := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_pure, Set.mem_singleton_iff] at hres
    subst hres; exact ⟨le_rfl, le_rfl⟩
  · intro totalSteps hle
    have hsplit : totalSteps = st + (totalSteps - st) := by omega
    apply ProbEq.of_eq
    conv_lhs => rw [hsplit]
    rw [executeRandomized_of_cps h]
    simp [map_eq_bind_pure_comp]

theorem RandCps.of_rand64 {image : Image} {regions : Option MemoryRegions}
    {idx : Nat} (hidx : idx < 2 ^ 18) {s : State}
    (hpc : s.pc = CellClear64.pcAt idx)
    (hcode : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 2#64) :
    RandCps image regions s
      ((fun w => ((s.setReg .x10 w).setPC (CellClear64.pcAt (idx + 1)), 1, 1)) <$>
        ($ᵗ BitVec 64)) 1 1 := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_map, Set.mem_image] at hres
    rcases hres with ⟨_, _, rfl⟩
    exact ⟨le_rfl, le_rfl⟩
  · intro totalSteps hle
    have hsplit : totalSteps = 1 + (totalSteps - 1) := by omega
    apply ProbEq.of_eq
    conv_lhs => rw [hsplit]
    rw [executeRandomized_rand64 hidx hpc hcode hx5]
    simp [bind_map_left]

/-- Sequential composition of two `RandCps` blocks! -/
theorem RandCps.bind {image : Image} {regions : Option MemoryRegions}
    {s : State} {comp1 : ProbComp (State × Nat × Nat)} {st1 cy1 st2 cy2 : Nat}
    {comp2 : State → ProbComp (State × Nat × Nat)}
    (h1 : RandCps image regions s comp1 st1 cy1)
    (h2 : ∀ res ∈ support comp1, RandCps image regions res.1 (comp2 res.1) st2 cy2) :
    RandCps image regions s
      (do
        let r1 ← comp1
        let r2 ← comp2 r1.1
        pure (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2))
      (st1 + st2) (cy1 + cy2) := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hres
    rcases hres with ⟨r1, hr1, r2, hr2, rfl⟩
    have hb1 := h1.1 r1 hr1
    have hb2 := (h2 r1 hr1).1 r2 hr2
    exact ⟨Nat.add_le_add hb1.1 hb2.1, Nat.add_le_add hb1.2 hb2.2⟩
  · intro totalSteps hle
    refine (h1.2 totalSteps (by omega)).trans ?_
    simp only [bind_assoc]
    refine ProbEq.bind_congr_right comp1 _ _ fun r1 hr1 => ?_
    have hb1 := h1.1 r1 hr1
    have hstep2 := (h2 r1 hr1).2 (totalSteps - r1.2.1) (by omega)
    have hmap := hstep2.map (fun r : Execution => r.charge r1.2.2)
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind] at hmap
    refine hmap.trans ?_
    refine ProbEq.bind_congr_right (comp2 r1.1) _ _ fun r2 _ => ?_
    apply ProbEq.of_eq
    have hsub : totalSteps - r1.2.1 - r2.2.1 = totalSteps - (r1.2.1 + r2.2.1) := by omega
    rw [hsub]
    congr 1; funext r
    simp only [Function.comp_apply, Riscv.Execution.charge]
    congr 1; congr 1; omega

/-- Terminal `RandCps` into deterministic successful `HALT` gives BOTH exact `ProbEq` AND
100%-support `withinResources budget`! -/
theorem RandCps.finish_det_success {image : Image} {regions : Option MemoryRegions}
    {s : State} {comp : ProbComp (State × Nat × Nat)} {stMax cyMax stOut cyOut budget : Nat}
    {postState : State → State} {postCy : State → Nat}
    (h : RandCps image regions s comp stMax cyMax)
    (hpost : ∀ res ∈ support comp,
      postCy res.1 ≤ cyOut ∧
      ∀ fuel, stOut ≤ fuel →
        Riscv.execute image fuel res.1 regions =
          { exit := .success, state := postState res.1, cycles := postCy res.1 })
    (hbud : stMax + stOut ≤ budget ∧ cyMax + cyOut ≤ budget) :
    ProbEq (executeRandomized image budget s regions)
      ((fun res =>
        ({ exit := .success, state := postState res.1, cycles := res.2.2 + postCy res.1 } : Execution))
        <$> comp) := by
  refine (h.2 budget (by omega)).trans ?_
  rw [map_eq_bind_pure_comp]
  refine ProbEq.bind_congr_right comp _ _ fun res hres => ?_
  have hb := h.1 res hres
  have hp := (hpost res hres).2 (budget - res.2.1) (by omega)
  apply ProbEq.of_eq
  rw [executeRandomized_of_det_success image (budget - res.2.1) res.1 (postState res.1) (postCy res.1) regions hp]
  simp [Riscv.Execution.charge]

theorem RandCps.withinResources_of_finish {image : Image} {regions : Option MemoryRegions}
    {s : State} {comp : ProbComp (State × Nat × Nat)} {stMax cyMax stOut cyOut budget : Nat}
    {postState : State → State} {postCy : State → Nat}
    (h : RandCps image regions s comp stMax cyMax)
    (hpost : ∀ res ∈ support comp,
      postCy res.1 ≤ cyOut ∧
      ∀ fuel, stOut ≤ fuel →
        Riscv.execute image fuel res.1 regions =
          { exit := .success, state := postState res.1, cycles := postCy res.1 })
    (hbud : stMax + stOut ≤ budget ∧ cyMax + cyOut ≤ budget) :
    ∀ r ∈ support (executeRandomized image budget s regions), r.withinResources budget := by
  have heq := (h.finish_det_success hpost hbud).1
  intro r hr
  rw [heq, support_map] at hr
  rcases hr with ⟨res, hres, rfl⟩
  have hb := h.1 res hres
  have hp := (hpost res hres).1
  exact ⟨Or.inl rfl, by dsimp only; omega⟩

end HermiteSVP.W4.Encode

#print axioms HermiteSVP.W4.Encode.decode_w4EncodeInstr
#print axioms HermiteSVP.W4.Encode.executeRandomized_of_cps
#print axioms HermiteSVP.W4.Encode.executeRandomized_of_det_success
#print axioms HermiteSVP.W4.Encode.executeRandomized_rand64
#print axioms HermiteSVP.W4.Encode.RandCps.bind
#print axioms HermiteSVP.W4.Encode.RandCps.finish_det_success
#print axioms HermiteSVP.W4.Encode.RandCps.withinResources_of_finish
