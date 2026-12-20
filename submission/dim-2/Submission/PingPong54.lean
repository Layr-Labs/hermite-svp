import Submission.Input
import Submission.Iterations

namespace HermiteSVP.PingPong54

open Riscv RiscvZkvm.Rv64 RiscvCandidate HermiteSVP.Gauss35

/-! ### Exact 54-instruction RV64IM image (`S = 4288` bits, `W = 289` cycles) -/

def codeWords : List (BitVec 32) :=
  [ 8729603, 215351395, 17118339, 25508099, 33896835,
    42208819, 53022387, 31328819, 43290163, 54103731,
    31328947, 43257395, 54070963, 31327027, 1250067,
    33821715, 19137587, 33854611, 20219059, 55241315,
    54742579, 29372083, 31329843, 1075731987, 55447219,
    1104347955, 40767283, 1105889971, 88798307, 1104347955,
    42864307, 1104446643, 55791155, 29372083, 31329843,
    1075731987, 56495795, 1104347955, 40767283, 1105857075,
    22706787, 1104347955, 43912883, 1104413747, 4196397167,
    295955, 264475, 1092879411, 1107579923, 8761379,
    19248163, 1049235, 1299, 115 ]

def image : Image := { code := codeWords, data := [] }

private abbrev word := BitVec.ofNat 64
private abbrev pcOf (idx : Nat) : BitVec 64 := BitVec.ofNat 64 (0x1000 + 4 * idx)

private def instrMatches (idx : Nat) (ins : Instr) : Bool :=
  match codeWords[idx]? >>= decodeInstruction with
  | some (.base i) => decide (i = ins)
  | _ => false

private lemma fetch_of_instrMatches {idx : Nat} {ins : Instr} {s : State}
    (hm : instrMatches idx ins = true) (hpc : s.pc = pcOf idx) (hlt : idx < 54) :
    fetch image s = some (.base ins) := by
  unfold instrMatches at hm
  cases h : codeWords[idx]? >>= decodeInstruction with
  | none => rw [h] at hm; simp at hm
  | some x =>
    rw [h] at hm
    cases x with
    | base i =>
      simp only [decide_eq_true_eq] at hm
      subst hm
      exact fetch_of_code image s idx (.base i) (by omega) hpc h
    | word _ _ _ _ => simp at hm
    | sraiw _ _ _ => simp at hm

private lemma pcOf_add4 (idx : Nat) (_h : idx < 54) : pcOf idx + 4#64 = pcOf (idx + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [pcOf, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private def off13 (idx tgt : Nat) : BitVec 13 :=
  BitVec.ofInt 13 ((4 : Int) * (tgt : Int) - 4 * (idx : Int))

private def off21 (idx tgt : Nat) : BitVec 21 :=
  BitVec.ofInt 21 ((4 : Int) * (tgt : Int) - 4 * (idx : Int))

private lemma pcOf_add_off13 (idx tgt : Nat) (h1 : idx < 54) (h2 : tgt < 54) :
    pcOf idx + signExtend13 (off13 idx tgt) = pcOf tgt := by
  have hi : -(2^12 : Int) ≤ (4 : Int) * (tgt : Int) - 4 * (idx : Int) := by omega
  have hj : (4 : Int) * (tgt : Int) - 4 * (idx : Int) < 2^12 := by omega
  have hse : signExtend13 (off13 idx tgt) = BitVec.ofInt 64 ((4 : Int) * (tgt : Int) - 4 * (idx : Int)) := by
    apply BitVec.eq_of_toInt_eq
    unfold signExtend13 off13
    rw [BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_ofInt_eq_self (by decide) hi hj,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [hse]
  have hf : pcOf idx = BitVec.ofInt 64 (0x1000 + 4 * (idx : Int)) := by
    apply BitVec.eq_of_toNat_eq; simp [pcOf, BitVec.toNat_ofInt]; omega
  have ht : pcOf tgt = BitVec.ofInt 64 (0x1000 + 4 * (tgt : Int)) := by
    apply BitVec.eq_of_toNat_eq; simp [pcOf, BitVec.toNat_ofInt]; omega
  rw [hf, ht, ofInt_add]; congr 1; omega

private lemma pcOf_add_off21 (idx tgt : Nat) (h1 : idx < 54) (h2 : tgt < 54) :
    pcOf idx + signExtend21 (off21 idx tgt) = pcOf tgt := by
  have hi : -(2^20 : Int) ≤ (4 : Int) * (tgt : Int) - 4 * (idx : Int) := by omega
  have hj : (4 : Int) * (tgt : Int) - 4 * (idx : Int) < 2^20 := by omega
  have hse : signExtend21 (off21 idx tgt) = BitVec.ofInt 64 ((4 : Int) * (tgt : Int) - 4 * (idx : Int)) := by
    apply BitVec.eq_of_toInt_eq
    unfold signExtend21 off21
    rw [BitVec.toInt_signExtend_of_le (by decide),
      BitVec.toInt_ofInt_eq_self (by decide) hi hj,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [hse]
  have hf : pcOf idx = BitVec.ofInt 64 (0x1000 + 4 * (idx : Int)) := by
    apply BitVec.eq_of_toNat_eq; simp [pcOf, BitVec.toNat_ofInt]; omega
  have ht : pcOf tgt = BitVec.ofInt 64 (0x1000 + 4 * (tgt : Int)) := by
    apply BitVec.eq_of_toNat_eq; simp [pcOf, BitVec.toNat_ofInt]; omega
  rw [hf, ht, ofInt_add]; congr 1; omega

/-! ### SWAR packing `(ux << 32) + uy` and bit-vector bridges -/

def pack (u : Vec2) : Int := u.x * (2^32 : Nat) + u.y

private lemma pack_subMul (u v : Vec2) (q : Int) :
    pack (v.subMul q u) = pack v - q * pack u := by
  unfold pack Vec2.subMul; ring

private lemma ofInt_slli32 (a : Int) :
    BitVec.ofInt 64 a <<< (32 : Nat) = BitVec.ofInt 64 (a * (2^32 : Nat)) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofInt 64 a * BitVec.ofInt 64 (2^32 : Nat) = BitVec.ofInt 64 (a * (2^32 : Nat))
  rw [ofInt_mul]

private lemma ofInt_addiw0_pack {ux uy : Int} (hy1 : -(2^31 : Int) ≤ uy) (hy2 : uy < 2^31) :
    ((BitVec.ofInt 64 (ux * (2^32 : Nat) + uy)).truncate 32 +
      ((signExtend12 0#12).truncate 32)).signExtend 64 = BitVec.ofInt 64 uy := by
  have hz : (signExtend12 0#12).truncate 32 = 0#32 := by decide
  rw [hz, BitVec.add_zero]
  have htr : (BitVec.ofInt 64 (ux * (2^32 : Nat) + uy)).truncate 32 = BitVec.ofInt 32 uy := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have h64 : ((2^64 : Nat) : Int) = (2^64 : Int) := by norm_num
    have h32 : ((2^32 : Nat) : Int) = (2^32 : Int) := by norm_num
    rw [h64, h32]
    have hmod : ((ux * (2^32 : Int) + uy) % (2^64 : Int)) % (2^32 : Int) = uy % (2^32 : Int) := by
      have hdvd : (2^32 : Int) ∣ (2^64 : Int) := ⟨2^32, by norm_num⟩
      rw [Int.emod_emod_of_dvd _ hdvd, Int.add_comm]
      exact Int.add_mul_emod_self_right uy ux (2^32)
    have hnn1 : 0 ≤ (ux * (2^32 : Int) + uy) % (2^64 : Int) := Int.emod_nonneg _ (by norm_num)
    have hnn2 : 0 ≤ uy % (2^32 : Int) := Int.emod_nonneg _ (by norm_num)
    have hcast_eq : (((ux * (2^32 : Nat) + uy) % (2^64 : Int)).toNat % 2^32 : Int) =
        (uy % (2^32 : Int)).toNat := by
      rw [Int.toNat_of_nonneg (by exact_mod_cast hnn1), Int.toNat_of_nonneg hnn2]
      exact hmod
    omega
  rw [htr]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_ofInt_eq_self (by decide) hy1 hy2,
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

private lemma ofInt_srai32 {a : Int} (ha1 : -(2^31 : Int) ≤ a) (ha2 : a < 2^31) :
    (BitVec.ofInt 64 (a * (2^32 : Nat))).sshiftRight 32 = BitVec.ofInt 64 a := by
  apply BitVec.eq_of_toInt_eq
  have h32 : ((2^32 : Nat) : Int) = 2^32 := by norm_num
  have h63 : (2^31 : Int) * 2^32 = 2^63 := by norm_num
  have hlo : -(2^63 : Int) ≤ a * (2^32 : Nat) := by nlinarith
  have hhi : a * (2^32 : Nat) < 2^63 := by nlinarith
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt_eq_self (by decide) hlo hhi,
    Int.shiftRight_eq_div_pow, Int.mul_ediv_cancel a (by norm_num),
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

/-! ### Helper execution lemmas -/

private lemma permits_of_in (regions : MemoryRegions) (addr : Nat) (store : Bool)
    (hlt : addr < 2^64)
    (h : regionContains regions.input addr 8 = true ∨
         regionContains regions.output addr 8 = true ∨
         regionContains regions.scratch addr 8 = true) :
    regions.permits image (word addr).toNat 8 store = true := by
  have hw : (word addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hlt)
  rw [hw]
  rcases h with h | h | h <;> simp [MemoryRegions.permits, h]

private lemma accessValid_of_nat {addr : Nat} (hlt : addr + 8 ≤ MEMORY_BYTES) (hal : addr % 8 = 0) :
    accessValid (word addr) 8 = true := by
  have h64 : addr < 2^64 := by unfold MEMORY_BYTES at hlt; omega
  have hnat : (word addr).toNat = addr := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, hlt, hal]

private lemma run_ld (regs : MemoryRegions) {s : State} {idx : Nat} {rd rs1 : Reg} {imm : BitVec 12}
    {addr : Nat}
    (hm : instrMatches idx (.LD rd rs1 imm) = true) (hpc : s.pc = pcOf idx)
    (hlt : idx < 54) (hnz : rd ≠ .x0)
    (haddr : s.getReg rs1 + signExtend12 imm = word addr)
    (hperm : regs.permits image (word addr).toNat 8 false = true)
    (hval : accessValid (word addr) 8 = true) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf (idx + 1) ∧
      s'.getReg rd = s.getMem (word addr) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) ∧
      (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨execInstrBr s (.LD rd rs1 imm),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc hlt)
      (by change regs.permits image (s.getReg rs1 + signExtend12 imm).toNat 8 false = true
          rw [haddr]; exact hperm)
      (by change (if accessValid (s.getReg rs1 + signExtend12 imm) 8 then some _ else none) = some _
          rw [haddr, hval]; rfl), ?_, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, pcOf_add4 idx hlt]
  · change ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 imm))).setPC _).getReg rd = _
    rw [haddr]; cases rd <;> simp_all [MachineState.getReg, MachineState.setReg, MachineState.setPC]
  · intro r hne
    change ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 imm))).setPC _).getReg r = s.getReg r
    generalize s.getMem (s.getReg rs1 + signExtend12 imm) = v
    unfold MachineState.getReg MachineState.setPC MachineState.setReg
    split
    · rfl
    · split
      · rfl
      · simp [hne]
  · intro a; simp [execInstrBr, MachineState.getMem, MachineState.setReg, MachineState.setPC]

private lemma run_alu (regs : MemoryRegions) {s : State} {idx : Nat} {ins : Instr} {rd : Reg}
    {val : BitVec 64}
    (hm : instrMatches idx ins = true) (hpc : s.pc = pcOf idx) (hlt : idx < 54)
    (hall : instructionMemoryAllowed (some regs) image s (.base ins) = true)
    (hstep : ordinaryStep s (.base ins) = some ((s.setReg rd val).setPC (s.pc + 4#64)))
    (hnz : rd ≠ .x0) :
    ∃ s', GuardedRunsLE regs image s s' 1 (instructionCycles (.base ins)) ∧
      s'.pc = pcOf (idx + 1) ∧ s'.getReg rd = val ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨(s.setReg rd val).setPC (s.pc + 4#64),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc hlt) hall hstep,
    by change s.pc + 4#64 = _; rw [hpc, pcOf_add4 idx hlt],
    by cases rd <;> simp_all [MachineState.getReg, MachineState.setReg, MachineState.setPC],
    fun r hne => by
      unfold MachineState.getReg MachineState.setPC MachineState.setReg
      split
      · rfl
      · split
        · rfl
        · simp [hne],
    fun a => by simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]⟩

private lemma run_beq (regs : MemoryRegions) {s : State} {idx tgt : Nat} {rs1 rs2 : Reg}
    (hm : instrMatches idx (.BEQ rs1 rs2 (off13 idx tgt)) = true) (hpc : s.pc = pcOf idx)
    (h1 : idx < 54) (h2 : tgt < 54) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧
      s'.pc = (if (s.getReg rs1 == s.getReg rs2) = true then pcOf tgt else pcOf (idx + 1)) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨execInstrBr s (.BEQ rs1 rs2 (off13 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_, ?_⟩
  · dsimp [execInstrBr]
    split
    · simp only [MachineState.setPC, hpc, pcOf_add_off13 idx tgt h1 h2]
    · simp only [MachineState.setPC, hpc, pcOf_add4 idx h1]
  · intro r; dsimp [execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]
  · intro a; dsimp [execInstrBr]; split <;> simp [MachineState.getMem, MachineState.setPC]

private lemma run_bltu (regs : MemoryRegions) {s : State} {idx tgt : Nat} {rs1 rs2 : Reg}
    (hm : instrMatches idx (.BLTU rs1 rs2 (off13 idx tgt)) = true) (hpc : s.pc = pcOf idx)
    (h1 : idx < 54) (h2 : tgt < 54) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧
      s'.pc = (if (s.getReg rs1).ult (s.getReg rs2) = true then pcOf tgt else pcOf (idx + 1)) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨execInstrBr s (.BLTU rs1 rs2 (off13 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_, ?_⟩
  · dsimp [execInstrBr]
    split
    · simp only [MachineState.setPC, hpc, pcOf_add_off13 idx tgt h1 h2]
    · simp only [MachineState.setPC, hpc, pcOf_add4 idx h1]
  · intro r; dsimp [execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]
  · intro a; dsimp [execInstrBr]; split <;> simp [MachineState.getMem, MachineState.setPC]

private lemma run_bgeu (regs : MemoryRegions) {s : State} {idx tgt : Nat} {rs1 rs2 : Reg}
    (hm : instrMatches idx (.BGEU rs1 rs2 (off13 idx tgt)) = true) (hpc : s.pc = pcOf idx)
    (h1 : idx < 54) (h2 : tgt < 54) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧
      s'.pc = (if ¬ (s.getReg rs1).ult (s.getReg rs2) = true then pcOf tgt else pcOf (idx + 1)) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨execInstrBr s (.BGEU rs1 rs2 (off13 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_, ?_⟩
  · dsimp [execInstrBr]
    split
    · simp only [MachineState.setPC, hpc, pcOf_add_off13 idx tgt h1 h2]
    · simp only [MachineState.setPC, hpc, pcOf_add4 idx h1]
  · intro r; dsimp [execInstrBr]; split <;> simp [MachineState.getReg, MachineState.setPC]
  · intro a; dsimp [execInstrBr]; split <;> simp [MachineState.getMem, MachineState.setPC]

private lemma run_jal0 (regs : MemoryRegions) {s : State} {idx tgt : Nat}
    (hm : instrMatches idx (.JAL .x0 (off21 idx tgt)) = true) (hpc : s.pc = pcOf idx)
    (h1 : idx < 54) (h2 : tgt < 54) :
    ∃ s', GuardedRunsLE regs image s s' 1 1 ∧ s'.pc = pcOf tgt ∧
      (∀ r, s'.getReg r = s.getReg r) ∧ (∀ a, s'.getMem a = s.getMem a) := by
  refine ⟨execInstrBr s (.JAL .x0 (off21 idx tgt)),
    GuardedRunsLE.ordinary (fetch_of_instrMatches hm hpc h1) rfl rfl, ?_, ?_, ?_⟩
  · dsimp [execInstrBr]; simp only [MachineState.setPC, hpc, pcOf_add_off21 idx tgt h1 h2]
  · intro r; dsimp [execInstrBr]; simp [MachineState.getReg, MachineState.setReg, MachineState.setPC]
  · intro a; dsimp [execInstrBr]; simp [MachineState.getMem, MachineState.setReg, MachineState.setPC]

/-! ### Phase A (`20..31`) & Phase B (`32..44`) refinement -/

private def vecToFin2 (w : Vec2) : Fin 2 → Int :=
  fun i => match i with | ⟨0, _⟩ => w.x | ⟨1, _⟩ => w.y

private lemma inLattice_subMul {basis : Basis 2} {u v : Vec2} (q : Int)
    (hu : InLattice basis (vecToFin2 u)) (hv : InLattice basis (vecToFin2 v)) :
    InLattice basis (vecToFin2 (v.subMul q u)) := by
  obtain ⟨cu, hcu⟩ := hu; obtain ⟨cv, hcv⟩ := hv
  refine ⟨fun j => cv j - q * cu j, fun i => ?_⟩
  have h1 := hcu i; have h2 := hcv i
  fin_cases i <;> (simp only [vecToFin2, Vec2.subMul, Fin.sum_univ_two] at h1 h2 ⊢; rw [h1, h2]; ring)

private lemma coords_bound_of_norm_lt {w : Vec2} (h : w.norm < 2^35) :
    (-(2^31 : Int) ≤ w.x ∧ w.x < 2^31) ∧ (-(2^31 : Int) ≤ w.y ∧ w.y < 2^31) := by
  have hx2 : w.x^2 < 2^35 := by have := sq_nonneg w.y; unfold Vec2.norm at h; linarith
  have hy2 : w.y^2 < 2^35 := by have := sq_nonneg w.x; unfold Vec2.norm at h; linarith
  have hlim : (2^35 : Int) < (2^18)^2 := by norm_num
  have h18 : (2^18 : Int) < 2^31 := by norm_num
  have hxa : |w.x| < 2^18 := by nlinarith [sq_abs w.x, abs_nonneg w.x]
  have hya : |w.y| < 2^18 := by nlinarith [sq_abs w.y, abs_nonneg w.y]
  rw [abs_lt] at hxa hya
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private structure PhaseInv (isA : Bool) (u v : Vec2) (outBase : Nat) (s : State) : Prop where
  pc : s.pc = pcOf (if isA then 20 else 32)
  a1 : s.getReg .x11 = word outBase
  up : s.getReg (if isA then .x8 else .x9) = BitVec.ofInt 64 (pack u)
  vp : s.getReg (if isA then .x9 else .x8) = BitVec.ofInt 64 (pack v)
  nu : s.getReg (if isA then .x20 else .x21) = BitVec.ofInt 64 u.norm
  nv : s.getReg (if isA then .x21 else .x20) = BitVec.ofInt 64 v.norm
  d2 : s.getReg .x6 = BitVec.ofInt 64 (2 * u.dot v)

private lemma round_bounds {u v : Vec2} (hnu : 1 ≤ u.norm) (huv : u.norm ≤ v.norm) (hnv : v.norm < 2^35) :
    -(2^63 : Int) + 1 ≤ 2 * u.dot v ∧ 2 * u.dot v < 2^63 ∧
    -(2^63 : Int) ≤ (2 * u.dot v).tdiv u.norm ∧ (2 * u.dot v).tdiv u.norm < 2^63 - 1 := by
  have hcs : (u.dot v)^2 ≤ u.norm * v.norm := by unfold Vec2.dot Vec2.norm; nlinarith [sq_nonneg (u.x * v.y - u.y * v.x)]
  have hsq : (2 * u.dot v)^2 ≤ (2 * v.norm)^2 := by nlinarith
  have hd2_abs : |2 * u.dot v| ≤ 2 * v.norm := by nlinarith [sq_abs (2 * u.dot v), abs_nonneg (2 * u.dot v)]
  have hd2_le := abs_le.mp hd2_abs
  have hm_abs : |(2 * u.dot v).tdiv u.norm| ≤ |2 * u.dot v| := by
    have hdiv := Int.mul_tdiv_add_tmod (2 * u.dot v) u.norm
    have h1 := Int.tmod_lt_of_pos (2 * u.dot v) (by omega : 0 < u.norm)
    by_cases hp : 0 ≤ 2 * u.dot v
    · have hm0 := Int.tdiv_nonneg hp (by omega : 0 ≤ u.norm)
      have hr0 := Int.tmod_nonneg (b := u.norm) hp
      rw [abs_of_nonneg hm0, abs_of_nonneg hp]; nlinarith
    · have hmn : (2 * u.dot v).tdiv u.norm ≤ 0 := by
        have := Int.tdiv_nonneg (show 0 ≤ -(2 * u.dot v) by omega) (by omega : 0 ≤ u.norm)
        rw [Int.neg_tdiv] at this; omega
      have hrn : (2 * u.dot v).tmod u.norm ≤ 0 := by
        have := Int.tmod_nonneg (b := u.norm) (show 0 ≤ -(2 * u.dot v) by omega)
        rw [Int.neg_tmod] at this; omega
      rw [abs_of_nonpos hmn, abs_of_nonpos (by omega)]; nlinarith
  have hm_le := abs_le.mp hm_abs
  have h36 : (2 * 2^35 : Int) < 2^62 := by norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Execute one phase (`Phase A` or `Phase B`):
- Terminal (`nv' ≥ nu`): reaches `exit_a` (pc `46`) with `x8 = pack u` in `14` cyc (`isA = true`) or `15` cyc (`isA = false`)!
- Nonterminal (`nv' < nu`): reaches `PhaseInv (!isA) v' u` in `18` cyc (`isA = true`) or `19` cyc (`isA = false`)! -/
private theorem step_phase {regs : MemoryRegions} {isA : Bool} {u v : Vec2} {outBase : Nat} {s : State}
    (hinv : PhaseInv isA u v outBase s)
    (hnu : 1 ≤ u.norm) (huv : u.norm ≤ v.norm) (hnv : v.norm < 2^35) :
    let v' := gaussNext u v
    (u.norm ≤ v'.norm ∧
      ∃ s_ex, GuardedRunsLE regs image s s_ex (if isA then 9 else 10) (if isA then 14 else 15) ∧
        s_ex.pc = pcOf 46 ∧ s_ex.getReg .x11 = word outBase ∧ s_ex.getReg .x8 = BitVec.ofInt 64 (pack u))
    ∨
    (v'.norm < u.norm ∧
      ∃ s', GuardedRunsLE regs image s s' (if isA then 12 else 13) (if isA then 18 else 19) ∧
        PhaseInv (!isA) v' u outBase s') := by
  set base := if isA then 20 else 32
  set uR := if isA then Reg.x8 else Reg.x9
  set vR := if isA then Reg.x9 else Reg.x8
  set nuR := if isA then Reg.x20 else Reg.x21
  set nvR := if isA then Reg.x21 else Reg.x20
  set exTgt := if isA then 46 else 45
  have hbase : base < 35 := by cases isA <;> decide
  have hm0 : instrMatches (base + 0) (.DIV .x28 .x6 nuR) = true := by cases isA <;> decide
  have hm1 : instrMatches (base + 1) (.SLT .x29 .x0 .x28) = true := by cases isA <;> decide
  have hm2 : instrMatches (base + 2) (.ADD .x28 .x28 .x29) = true := by cases isA <;> decide
  have hm3 : instrMatches (base + 3) (.SRAI .x28 .x28 1) = true := by cases isA <;> decide
  have hm4 : instrMatches (base + 4) (.MUL .x29 .x28 nuR) = true := by cases isA <;> decide
  have hm5 : instrMatches (base + 5) (.SUB .x6 .x6 .x29) = true := by cases isA <;> decide
  have hm6 : instrMatches (base + 6) (.MUL .x30 .x28 .x6) = true := by cases isA <;> decide
  have hm7 : instrMatches (base + 7) (.SUB nvR nvR .x30) = true := by cases isA <;> decide
  have hm8 : instrMatches (base + 8) (.BGEU nvR nuR (off13 (base + 8) exTgt)) = true := by cases isA <;> decide
  have hm9 : instrMatches (base + 9) (.SUB .x6 .x6 .x29) = true := by cases isA <;> decide
  have hm10 : instrMatches (base + 10) (.MUL .x29 .x28 uR) = true := by cases isA <;> decide
  have hm11 : instrMatches (base + 11) (.SUB vR vR .x29) = true := by cases isA <;> decide
  have hnvR_nz : nvR ≠ .x0 := by cases isA <;> decide
  have hvR_nz : vR ≠ .x0 := by cases isA <;> decide
  obtain ⟨s1, r1, pc1, hx28_1, reg1, _⟩ := run_alu regs hm0 hinv.pc (by omega) rfl rfl (by decide)
  obtain ⟨s2, r2, pc2, hx29_2, reg2, _⟩ := run_alu regs hm1 pc1 (by omega) rfl rfl (by decide)
  obtain ⟨s3, r3, pc3, hx28_3, reg3, _⟩ := run_alu regs hm2 pc2 (by omega) rfl rfl (by decide)
  obtain ⟨s4, r4, pc4, hx28_4, reg4, _⟩ := run_alu regs hm3 pc3 (by omega) rfl rfl (by decide)
  obtain ⟨s5, r5, pc5, hx29_5, reg5, _⟩ := run_alu regs hm4 pc4 (by omega) rfl rfl (by decide)
  obtain ⟨s6, r6, pc6, hx6_6, reg6, _⟩ := run_alu regs hm5 pc5 (by omega) rfl rfl (by decide)
  obtain ⟨s7, r7, pc7, hx30_7, reg7, _⟩ := run_alu regs hm6 pc6 (by omega) rfl rfl (by decide)
  obtain ⟨s8, r8, pc8, hnv_8, reg8, _⟩ := run_alu regs hm7 pc7 (by omega) rfl rfl hnvR_nz
  obtain ⟨s9, r9, pc9, reg9, _⟩ := run_bgeu regs hm8 pc8 (by omega) (by cases isA <;> decide)
  -- Track algebraic values!
  obtain ⟨hd_lo, hd_hi, hm_lo, hm_hi⟩ := round_bounds hnu huv hnv
  set m := (2 * u.dot v).tdiv u.norm
  set q := roundAway (u.dot v) u.norm
  set v' := gaussNext u v
  have hv_m : s1.getReg .x28 = BitVec.ofInt 64 m := by
    have hnu_b : u.norm < 2^63 := by linarith [show (2^35 : Int) < 2^63 by norm_num]
    have hnz : (BitVec.ofInt 64 u.norm == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have h1 := congrArg BitVec.toInt h
      rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) hnu_b] at h1
      have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
      rw [h0] at h1; omega
    rw [hx28_1, hinv.d2, hinv.nu]
    unfold rv64_div
    rw [hnz]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ofInt_sdiv hd_lo hd_hi hnu hnu_b
  have hv_slt : s2.getReg .x29 = BitVec.ofInt 64 (if 0 < m then 1 else 0) := by
    rw [hx29_2, show s1.getReg .x0 = 0#64 from rfl, hv_m]; exact ofInt_slt_zero hm_lo (by omega)
  have hv_m1 : s3.getReg .x28 = BitVec.ofInt 64 (m + if 0 < m then 1 else 0) := by
    rw [hx28_3, reg2 _ (by decide), hv_m, hv_slt, ofInt_add]
  have hv_q : s4.getReg .x28 = BitVec.ofInt 64 q := by
    rw [hx28_4, hv_m1]; exact ofInt_srai1 (by omega) (by omega)
  have hs4_nu : s4.getReg nuR = BitVec.ofInt 64 u.norm := by
    rw [reg4 _ (by cases isA <;> decide), reg3 _ (by cases isA <;> decide),
      reg2 _ (by cases isA <;> decide), reg1 _ (by cases isA <;> decide), hinv.nu]
  have hv_t1 : s5.getReg .x29 = BitVec.ofInt 64 (q * u.norm) := by
    rw [hx29_5, hv_q, hs4_nu, ofInt_mul]
  have hs5_d2 : s5.getReg .x6 = BitVec.ofInt 64 (2 * u.dot v) := by
    rw [reg5 _ (by decide), reg4 _ (by decide), reg3 _ (by decide), reg2 _ (by decide), reg1 _ (by decide), hinv.d2]
  have hv_dmid : s6.getReg .x6 = BitVec.ofInt 64 (2 * u.dot v - q * u.norm) := by
    rw [hx6_6, hs5_d2, hv_t1, ofInt_sub]
  have hs6_q : s6.getReg .x28 = BitVec.ofInt 64 q := by
    rw [reg6 _ (by decide), reg5 _ (by decide), hv_q]
  have hv_t2 : s7.getReg .x30 = BitVec.ofInt 64 (q * (2 * u.dot v - q * u.norm)) := by
    rw [hx30_7, hs6_q, hv_dmid, ofInt_mul]
  have hs7_nv : s7.getReg nvR = BitVec.ofInt 64 v.norm := by
    rw [reg7 _ (by cases isA <;> decide), reg6 _ (by cases isA <;> decide), reg5 _ (by cases isA <;> decide),
      reg4 _ (by cases isA <;> decide), reg3 _ (by cases isA <;> decide), reg2 _ (by cases isA <;> decide),
      reg1 _ (by cases isA <;> decide), hinv.nv]
  have hv_nv' : s8.getReg nvR = BitVec.ofInt 64 v'.norm := by
    rw [hnv_8, hs7_nv, hv_t2, ofInt_sub]
    dsimp only [v', gaussNext, q]; rw [Vec2.norm_subMul]
  have hs8_nu : s8.getReg nuR = BitVec.ofInt 64 u.norm := by
    rw [reg8 _ (by cases isA <;> decide), reg7 _ (by cases isA <;> decide), reg6 _ (by cases isA <;> decide),
      reg5 _ (by cases isA <;> decide), hs4_nu]
  have hs8_a1 : s8.getReg .x11 = word outBase := by
    rw [reg8 _ (by cases isA <;> decide), reg7 _ (by decide), reg6 _ (by decide), reg5 _ (by decide),
      reg4 _ (by decide), reg3 _ (by decide), reg2 _ (by decide), reg1 _ (by decide), hinv.a1]
  have hs8_u : s8.getReg uR = BitVec.ofInt 64 (pack u) := by
    rw [reg8 _ (by cases isA <;> decide), reg7 _ (by cases isA <;> decide), reg6 _ (by cases isA <;> decide),
      reg5 _ (by cases isA <;> decide), reg4 _ (by cases isA <;> decide), reg3 _ (by cases isA <;> decide),
      reg2 _ (by cases isA <;> decide), reg1 _ (by cases isA <;> decide), hinv.up]
  have hs8_v : s8.getReg vR = BitVec.ofInt 64 (pack v) := by
    rw [reg8 _ (by cases isA <;> decide), reg7 _ (by cases isA <;> decide), reg6 _ (by cases isA <;> decide),
      reg5 _ (by cases isA <;> decide), reg4 _ (by cases isA <;> decide), reg3 _ (by cases isA <;> decide),
      reg2 _ (by cases isA <;> decide), reg1 _ (by cases isA <;> decide), hinv.vp]
  have r09 : GuardedRunsLE regs image s s9 9 14 :=
    ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).weaken
      (by cases isA <;> decide) (by cases isA <;> decide)
  have hv'_le_nv : v'.norm ≤ v.norm := norm_subMul_le u v (by omega)
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hult_iff : (s8.getReg nvR).ult (s8.getReg nuR) = true ↔ v'.norm < u.norm := by
    rw [hv_nv', hs8_nu]
    exact ofInt_ult_iff v'.norm_nonneg (by linarith) (by omega) (by linarith)
  by_cases hdone : u.norm ≤ v'.norm
  · left
    have hnot : ¬ (s8.getReg nvR).ult (s8.getReg nuR) = true := by rw [hult_iff]; omega
    simp only [hnot] at pc9
    cases isA
    · -- Phase B terminal: pc9 = 45 (exit_b: ADDI x8, x9, 0) -> pc = 46!
      obtain ⟨s10, r10, pc10, hx8_10, reg10, _⟩ :=
        run_alu regs (show instrMatches 45 (.ADDI .x8 .x9 0) = true by decide) pc9 (by omega) rfl rfl (by decide)
      refine ⟨hdone, s10, (r09.thenDo r10).weaken (by decide) (by decide), pc10,
        by rw [reg10 _ (by decide), reg9, hs8_a1], ?_⟩
      simp only [uR, Bool.false_eq_true, ↓reduceIte] at hs8_u
      rw [hx8_10, reg9, hs8_u]; simp [signExtend12]
    · -- Phase A terminal: pc9 = 46 already!
      simp only [uR, ↓reduceIte] at hs8_u
      exact ⟨hdone, s9, r09, pc9, by rw [reg9, hs8_a1], by rw [reg9, hs8_u]⟩
  · right
    have hv'_lt : v'.norm < u.norm := by omega
    have hult : (s8.getReg nvR).ult (s8.getReg nuR) = true := hult_iff.mpr hv'_lt
    simp only [hult, not_true_eq_false, ↓reduceIte] at pc9
    obtain ⟨s10, r10, pc10, hx6_10, reg10, _⟩ := run_alu regs hm9 pc9 (by omega) rfl rfl (by decide)
    obtain ⟨s11, r11, pc11, hx29_11, reg11, _⟩ := run_alu regs hm10 pc10 (by omega) rfl rfl (by decide)
    obtain ⟨s12, r12, pc12, hv_12, reg12, _⟩ := run_alu regs hm11 pc11 (by omega) rfl rfl hvR_nz
    have hs12_a1 : s12.getReg .x11 = word outBase := by
      rw [reg12 _ (by cases isA <;> decide), reg11 _ (by decide), reg10 _ (by decide), reg9, hs8_a1]
    have hs12_u : s12.getReg uR = BitVec.ofInt 64 (pack u) := by
      rw [reg12 _ (by cases isA <;> decide), reg11 _ (by cases isA <;> decide),
        reg10 _ (by cases isA <;> decide), reg9, hs8_u]
    have hs12_nu : s12.getReg nuR = BitVec.ofInt 64 u.norm := by
      rw [reg12 _ (by cases isA <;> decide), reg11 _ (by cases isA <;> decide),
        reg10 _ (by cases isA <;> decide), reg9, hs8_nu]
    have hs12_nv : s12.getReg nvR = BitVec.ofInt 64 v'.norm := by
      rw [reg12 _ (by cases isA <;> decide), reg11 _ (by cases isA <;> decide),
        reg10 _ (by cases isA <;> decide), reg9, hv_nv']
    have hs12_d2 : s12.getReg .x6 = BitVec.ofInt 64 (2 * v'.dot u) := by
      have hx6_8 : s8.getReg .x6 = BitVec.ofInt 64 (2 * u.dot v - q * u.norm) := by
        rw [reg8 _ (by cases isA <;> decide), reg7 _ (by decide), hv_dmid]
      have hx29_8 : s8.getReg .x29 = BitVec.ofInt 64 (q * u.norm) := by
        rw [reg8 _ (by cases isA <;> decide), reg7 _ (by decide), reg6 _ (by decide), hv_t1]
      rw [reg12 _ (by cases isA <;> decide), reg11 _ (by decide), hx6_10, reg9, reg9, hx6_8, hx29_8,
        ofInt_sub, Vec2.dot_comm v' u]
      dsimp only [v', gaussNext, q]; rw [Vec2.dot_subMul]; congr 1; ring
    have hs12_v : s12.getReg vR = BitVec.ofInt 64 (pack v') := by
      have hq10 : s10.getReg .x28 = BitVec.ofInt 64 q := by
        rw [reg10 _ (by decide), reg9, reg8 _ (by cases isA <;> decide), reg7 _ (by decide), hs6_q]
      have hu10 : s10.getReg uR = BitVec.ofInt 64 (pack u) := by
        rw [reg10 _ (by cases isA <;> decide), reg9, hs8_u]
      rw [hv_12, reg11 _ (by cases isA <;> decide), reg10 _ (by cases isA <;> decide), reg9, hs8_v,
        hx29_11, hq10, hu10, ofInt_mul, ofInt_sub, ← pack_subMul]
      rfl
    have r012 : GuardedRunsLE regs image s s12 12 18 :=
      (((r09.thenDo r10).thenDo r11).thenDo r12).weaken (by cases isA <;> decide) (by cases isA <;> decide)
    cases isA
    · -- Phase B nonterminal: execute JAL x0, 20 at idx 44!
      have hm12 : instrMatches 44 (.JAL .x0 (off21 44 20)) = true := by decide
      obtain ⟨s13, r13, pc13, reg13, _⟩ := run_jal0 regs hm12 pc12 (by omega) (by omega)
      refine ⟨hv'_lt, s13, (r012.thenDo r13).weaken (by decide) (by decide),
        ⟨pc13, by rw [reg13, hs12_a1], by rw [reg13]; exact hs12_v, by rw [reg13]; exact hs12_u,
         by rw [reg13]; exact hs12_nv, by rw [reg13]; exact hs12_nu, by rw [reg13, hs12_d2]⟩⟩
    · -- Phase A nonterminal: falls straight through to idx 32 (Phase B)!
      refine ⟨hv'_lt, s12, r012,
        ⟨pc12, hs12_a1, hs12_v, hs12_u, hs12_nv, hs12_nu, hs12_d2⟩⟩

/-- Exact ping-pong cycle budget from `PhaseInv isA` with at most `rem` nonterminal rounds left! -/
private def phaseStepCap : Bool → Nat → Nat
  | true,  0       => 9
  | false, 0       => 10
  | true,  rem + 1 => 12 + phaseStepCap false rem
  | false, rem + 1 => 13 + phaseStepCap true rem

private def phaseCycCap : Bool → Nat → Nat
  | true,  0       => 14
  | false, 0       => 15
  | true,  rem + 1 => 18 + phaseCycCap false rem
  | false, rem + 1 => 19 + phaseCycCap true rem

private lemma phase_caps_ge_base (isA : Bool) (rem : Nat) :
    (if isA then 9 else 10) ≤ phaseStepCap isA rem ∧
    (if isA then 14 else 15) ≤ phaseCycCap isA rem := by
  cases rem with
  | zero => cases isA <;> decide
  | succ r => cases isA <;> simp [phaseStepCap, phaseCycCap] <;> omega

private theorem pingpong_rounds {regs : MemoryRegions} {basis : Basis 2} {outBase : Nat}
    (hdet : basis.det ≠ 0) :
    ∀ (rem : Nat) {isA : Bool} {u v : Vec2} {s : State},
      PhaseInv isA u v outBase s →
      InLattice basis (vecToFin2 u) → InLattice basis (vecToFin2 v) →
      |u.det v| = |basis.det| →
      1 ≤ u.norm → u.norm ≤ v.norm → v.norm < 2^35 →
      ¬ NontermRounds (rem + 1) u v →
      ∃ (w w' : Vec2) (s_ex : State),
        GuardedRunsLE regs image s s_ex (phaseStepCap isA rem) (phaseCycCap isA rem) ∧
        s_ex.pc = pcOf 46 ∧ s_ex.getReg .x11 = word outBase ∧ s_ex.getReg .x8 = BitVec.ofInt 64 (pack w) ∧
        w.norm < 2^35 ∧ InLattice basis (vecToFin2 w) ∧ |w.det w'| = |basis.det| ∧
        w.norm ≤ w'.norm ∧ |2 * w.dot w'| ≤ w.norm := by
  intro rem
  induction rem with
  | zero =>
    intro isA u v s hinv hu_lat hv_lat hdet_uv hnu huv hnv hnt
    rcases step_phase (regs := regs) hinv hnu huv hnv with ⟨hge, s_ex, rex, pcex, a1ex, x8ex⟩ | ⟨hlt, _⟩
    · refine ⟨u, gaussNext u v, s_ex, by cases isA <;> exact rex, pcex, a1ex, x8ex, by linarith, hu_lat,
        by dsimp only [gaussNext]; rw [Vec2.det_subMul]; exact hdet_uv, hge, ?_⟩
      have h := roundAway_rem_bound (dot := u.dot v) (by omega : 0 < u.norm)
      dsimp only [gaussNext]; rw [Vec2.dot_subMul]; exact h
    · exact absurd ⟨by omega, hlt, trivial⟩ hnt
  | succ r ih =>
    intro isA u v s hinv hu_lat hv_lat hdet_uv hnu huv hnv hnt
    rcases step_phase (regs := regs) hinv hnu huv hnv with ⟨hge, s_ex, rex, pcex, a1ex, x8ex⟩ | ⟨hlt, s', rstep, hinv'⟩
    · have ⟨hs_ge, hc_ge⟩ := phase_caps_ge_base isA (r + 1)
      refine ⟨u, gaussNext u v, s_ex, rex.weaken hs_ge hc_ge, pcex, a1ex, x8ex, by linarith, hu_lat,
        by dsimp only [gaussNext]; rw [Vec2.det_subMul]; exact hdet_uv, hge, ?_⟩
      have h := roundAway_rem_bound (dot := u.dot v) (by omega : 0 < u.norm)
      dsimp only [gaussNext]; rw [Vec2.dot_subMul]; exact h
    · set v' := gaussNext u v
      have hnt' : ¬ NontermRounds (r + 1) v' u := fun h => hnt ⟨by omega, hlt, h⟩
      have hdet' : |v'.det u| = |basis.det| := by
        dsimp only [v', gaussNext]; rw [Vec2.det_swap, abs_neg, Vec2.det_subMul]; exact hdet_uv
      have hv'_pos : 1 ≤ v'.norm := by
        have hnz : v'.det u ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hdet'; exact hdet (abs_eq_zero.mp hdet'.symm)
        unfold Vec2.norm; by_contra hle0
        have hx : v'.x = 0 := by nlinarith [sq_nonneg v'.x, sq_nonneg v'.y]
        have hy : v'.y = 0 := by nlinarith [sq_nonneg v'.x, sq_nonneg v'.y]
        apply hnz; unfold Vec2.det; rw [hx, hy]; ring
      obtain ⟨w, w', s_ex, rrest, pcex, a1ex, x8ex, hw_lt, hw_lat, hw_det, hw_le, hw_red⟩ :=
        ih hinv' (inLattice_subMul _ hu_lat hv_lat) hu_lat hdet' hv'_pos (le_of_lt hlt) (by linarith) hnt'
      refine ⟨w, w', s_ex, (rstep.thenDo rrest).weaken ?_ ?_, pcex, a1ex, x8ex,
        hw_lt, hw_lat, hw_det, hw_le, hw_red⟩
      · cases isA <;> simp [phaseStepCap]
      · cases isA <;> simp [phaseCycCap]

/-! ### Exit unpack (`46..48`) & `exit_store` (`49..53`) -/

private theorem step_exit_store {regs : MemoryRegions} {ux uy : Int} {outBase : Nat} {s : State}
    (hpc : s.pc = pcOf 49) (ha1 : s.getReg .x11 = word outBase)
    (hx8 : s.getReg .x8 = BitVec.ofInt 64 ux) (hx18 : s.getReg .x18 = BitVec.ofInt 64 uy)
    (halign : outBase % 8 = 0) (hhi : outBase + 16 ≤ MEMORY_BYTES)
    (hp0 : regs.permits image (word outBase).toNat 8 true = true)
    (hp1 : regs.permits image (word (outBase + 8)).toNat 8 true = true) :
    ∃ fin, GuardedRunsLE regs image s fin 4 4 ∧
      fetch image fin = some (.base .ECALL) ∧
      fin.getReg .x5 = 1#64 ∧ fin.getReg .x10 = 0#64 ∧
      fin.getMem (word outBase) = BitVec.ofInt 64 ux ∧
      fin.getMem (word (outBase + 8)) = BitVec.ofInt 64 uy := by
  have hbound : outBase + 8 < 2^64 := by unfold MEMORY_BYTES at hhi; omega
  let s1 := execInstrBr s  (.SD   .x11 .x8  0)
  let s2 := execInstrBr s1 (.SD   .x11 .x18 8)
  let s3 := execInstrBr s2 (.ADDI .x5  .x0  1)
  let s4 := execInstrBr s3 (.ADDI .x10 .x0  0)
  have pc1 : s1.pc = pcOf 50 := by change s.pc + 4#64 = _; rw [hpc]; rfl
  have pc2 : s2.pc = pcOf 51 := by change s1.pc + 4#64 = _; rw [pc1]; rfl
  have pc3 : s3.pc = pcOf 52 := by change s2.pc + 4#64 = _; rw [pc2]; rfl
  have pc4 : s4.pc = pcOf 53 := by change s3.pc + 4#64 = _; rw [pc3]; rfl
  have haddr0 : s.getReg .x11 + 0#64 = word outBase := by rw [ha1]; simp
  have haddr1 : s1.getReg .x11 + 8#64 = word (outBase + 8) := by
    change s.getReg .x11 + 8#64 = _; rw [ha1]
    apply BitVec.eq_of_toNat_eq; simp [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hav0 := accessValid_of_nat (addr := outBase) (by omega) halign
  have hav1 := accessValid_of_nat (addr := outBase + 8) (by omega) (by omega)
  have r04 : GuardedRunsLE regs image s s4 4 4 :=
    (GuardedRunsLE.ordinary (fetch_of_instrMatches (show instrMatches 49 (.SD .x11 .x8 0) = true by decide) hpc (by omega))
      (by change regs.permits image (s.getReg .x11 + 0#64).toNat 8 true = true; rw [haddr0]; exact hp0)
      (by change (if accessValid (s.getReg .x11 + 0#64) 8 then some s1 else none) = some s1; rw [haddr0, hav0]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (show instrMatches 50 (.SD .x11 .x18 8) = true by decide) pc1 (by omega))
      (by change regs.permits image (s1.getReg .x11 + 8#64).toNat 8 true = true; rw [haddr1]; exact hp1)
      (by change (if accessValid (s1.getReg .x11 + 8#64) 8 then some s2 else none) = some s2; rw [haddr1, hav1]; rfl))
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (show instrMatches 51 (.ADDI .x5 .x0 1) = true by decide) pc2 (by omega)) rfl rfl)
    |>.thenDo (GuardedRunsLE.ordinary (fetch_of_instrMatches (show instrMatches 52 (.ADDI .x10 .x0 0) = true by decide) pc3 (by omega)) rfl rfl)
  have hne : word (outBase + 8) ≠ word outBase := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound,
      Nat.mod_eq_of_lt (by omega : outBase < 2^64)] at this
    omega
  refine ⟨s4, r04, fetch_of_instrMatches (show instrMatches 53 .ECALL = true by decide) pc4 (by omega),
    rfl, rfl, ?_, ?_⟩
  · change (s1.setMem (s1.getReg .x11 + 8#64) (s1.getReg .x18)).getMem (word outBase) = _
    rw [haddr1]; simp only [MachineState.getMem, MachineState.setMem, beq_iff_eq, hne.symm, ↓reduceIte]
    change (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x8)).getMem (word outBase) = _
    rw [haddr0]; simp only [MachineState.getMem, MachineState.setMem, beq_self_eq_true, ↓reduceIte, hx8]
  · change (s1.setMem (s1.getReg .x11 + 8#64) (s1.getReg .x18)).getMem (word (outBase + 8)) = _
    rw [haddr1]; simp only [MachineState.getMem, MachineState.setMem, beq_self_eq_true, ↓reduceIte]
    exact hx18

/-! ### Main certified entry points `run_k1` (`7 ≤ 289`) and `run_k2` (`W = 289`) -/

theorem run_k1 {p : Nat} (hp : 1 ≤ p ∧ p ≤ 2) (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    let W := 289
    let S := 4288
    let result := execute image W (riscvDimensionInitial p image basis S 87967528 81863009)
      (some (dimensionRegions p 1 image S 87967528 81863009))
    result.exit = .success ∧
      HermiteShortVector 87967528 81863009 basis (riscvDimensionOutput p 1 87967528 81863009 result.state) ∧
      result.cycles ≤ W := by
  intro W S
  obtain ⟨hdet, hfit⟩ := input
  have iw : inputLimbs p = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have ow : outputLimbs p 87967528 81863009 = 1 := by rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hout : riscvDimensionOutputBase p 1 = 0x200010 := by
    rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have hbits : riscvDimensionEntryBits p ≤ 17 := by
    rcases hp with ⟨h1, h2⟩; interval_cases p <;> decide
  have himg_sz : image.byteSize = 216 := by decide
  set s0 := riscvDimensionInitial p image basis S 87967528 81863009
  set regs := dimensionRegions p 1 image S 87967528 81863009
  have hregs : regs = { input := (0x200000, 16), output := (0x200010, 8), scratch := (0x200018, 32) } := by
    change dimensionRegions p 1 image S 87967528 81863009 = _
    rcases hp with ⟨h1, h2⟩
    interval_cases p <;>
      simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
        himg_sz, DIMENSION_INPUT_BASE, WORD_BITS, S, iw, ow]
  have hld0 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    rw [hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hst0 : regs.permits image (word 0x200010).toNat 8 true = true := by
    rw [hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have hst1 : regs.permits image (word (0x200010 + 8)).toNat 8 true = true := by
    rw [hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inr (by decide)))
  have ha0_0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  obtain ⟨s1, r1, pc1, hx8_1, reg1, _⟩ := run_ld regs (show instrMatches 0 (.LD .x8 .x10 8) = true by decide)
    rfl (by omega) (by decide) (by rw [ha0_0]; rfl) hld0
    (accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE]))
  obtain ⟨s2, r2, pc2, reg2, _⟩ := run_beq regs (show instrMatches 1 (.BEQ .x12 .x13 (off13 1 49)) = true by decide)
    pc1 (by omega) (by omega)
  have heq12 : (s1.getReg .x12 == s1.getReg .x13) = true := by
    rw [reg1 .x12 (by decide), reg1 .x13 (by decide)]
    change (1#64 == BitVec.ofNat 64 (inputLimbs p)) = true; rw [iw]; decide
  simp only [heq12, ↓reduceIte] at pc2
  have ha1_2 : s2.getReg .x11 = word 0x200010 := by
    rw [reg2, reg1 .x11 (by decide)]; change BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = _; rw [hout]
  have hx8_2 : s2.getReg .x8 = BitVec.ofInt 64 (basis 0 0) := by
    rw [reg2, hx8_1]; exact initial_entry_k1 hp image basis S 87967528 81863009
  have hx18_2 : s2.getReg .x18 = BitVec.ofInt 64 0 := by
    rw [reg2, reg1 .x18 (by decide)]; rfl
  obtain ⟨fin, rexit, fecall, fx5, fx10, fm0, _⟩ :=
    step_exit_store (regs := regs) pc2 ha1_2 hx8_2 hx18_2 (by decide) (by norm_num [MEMORY_BYTES]) hst0 hst1
  obtain ⟨hexit, hstate, hcyc⟩ := ((r1.thenDo r2).thenDo rexit).halt_success (fuel := W) fecall fx5 fx10 (by omega)
  refine ⟨hexit, ?_, by omega⟩
  have hdec : riscvDimensionOutput p 1 87967528 81863009 (execute image W s0 (some regs)).state =
      fun _ => basis 0 0 := by
    funext i; fin_cases i
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero,
      hout, hstate]
    rw [fm0]
    have h0 := hfit 0 0
    have h17 : (2 ^ riscvDimensionEntryBits p : Nat) ≤ 2^17 := Nat.pow_le_pow_right (by omega) hbits
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hdec]
  have hnz : basis 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hdet
  refine ⟨fun h => hnz (congrFun h 0), ⟨fun _ => 1, fun i => by fin_cases i; simp⟩, ?_⟩
  unfold HermiteLengthBound
  have hsq : squaredNorm (fun _ : Fin 1 => basis 0 0) = (basis 0 0)^2 := by simp [squaredNorm]
  rw [hsq, show ((1 : Nat) : ℝ) = 1 by norm_num, inv_one, Real.rpow_one, Matrix.det_fin_one,
    Int.cast_pow, Real.sqrt_sq_eq_abs, ← Int.cast_abs]
  have habs_nn : (0 : ℝ) ≤ ((|basis 0 0| : Int) : ℝ) := by exact_mod_cast abs_nonneg (basis 0 0)
  have hratio : (1 : ℝ) ≤ (87967528 : ℝ) / (81863009 : ℝ) := by norm_num
  norm_num only [Nat.cast_ofNat]
  nlinarith

theorem run_k2 (basis : Basis 2) (input : RiscvDimensionInput 2 basis) :
    let W := 289
    let S := 4288
    let result := execute image W (riscvDimensionInitial 2 image basis S 87967528 81863009)
      (some (dimensionRegions 2 2 image S 87967528 81863009))
    result.exit = .success ∧
      HermiteShortVector 87967528 81863009 basis (riscvDimensionOutput 2 2 87967528 81863009 result.state) ∧
      result.cycles ≤ W := by
  intro W S
  obtain ⟨hdet, hfit⟩ := input
  have iw : inputLimbs 2 = 1 := by decide
  have ow : outputLimbs 2 87967528 81863009 = 1 := by decide
  have hbits : riscvDimensionEntryBits 2 = 17 := by decide
  rw [hbits] at hfit
  have himg_sz : image.byteSize = 216 := by decide
  have hregs : dimensionRegions 2 2 image S 87967528 81863009 =
      { input := (0x200000, 40), output := (0x200028, 16), scratch := (0x200038, 0) } := by
    simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, fixedSpaceBits,
      himg_sz, DIMENSION_INPUT_BASE, WORD_BITS, S, iw, ow]
  have hout : riscvDimensionOutputBase 2 2 = 0x200028 := by decide
  set s0 := riscvDimensionInitial 2 image basis S 87967528 81863009
  set regs := dimensionRegions 2 2 image S 87967528 81863009
  have hld0 : regs.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld1 : regs.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld2 : regs.permits image (word (DIMENSION_INPUT_BASE + 24)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hld3 : regs.permits image (word (DIMENSION_INPUT_BASE + 32)).toNat 8 false = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ false (by norm_num [DIMENSION_INPUT_BASE]) (Or.inl (by decide))
  have hst0 : regs.permits image (word 0x200028).toNat 8 true = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have hst1 : regs.permits image (word (0x200028 + 8)).toNat 8 true = true := by
    rw [show regs = _ from hregs]; exact permits_of_in _ _ true (by norm_num) (Or.inr (Or.inl (by decide)))
  have ha0_0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have ha1_0 : s0.getReg .x11 = word 0x200028 := by
    change BitVec.ofNat 64 (riscvDimensionOutputBase 2 2) = _; rw [hout]
  have hx12_0 : s0.getReg .x12 = 2#64 := rfl
  have hx13_0 : s0.getReg .x13 = 1#64 := by change BitVec.ofNat 64 (inputLimbs 2) = 1#64; rw [iw]
  -- Entry loads + BEQ (0..4, 5 cyc)
  obtain ⟨s1, r1, pc1, hx8_1, reg1, mem1⟩ := run_ld regs (show instrMatches 0 (.LD .x8 .x10 8) = true by decide)
    rfl (by omega) (by decide) (by rw [ha0_0]; rfl) hld0
    (accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE]))
  obtain ⟨s2, r2, pc2, reg2, mem2⟩ := run_beq regs (show instrMatches 1 (.BEQ .x12 .x13 (off13 1 49)) = true by decide)
    pc1 (by omega) (by omega)
  have hneq12 : (s1.getReg .x12 == s1.getReg .x13) = false := by
    rw [reg1 .x12 (by decide), reg1 .x13 (by decide), hx12_0, hx13_0]; decide
  simp only [hneq12, Bool.false_eq_true, ↓reduceIte] at pc2
  have ha0_2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by rw [reg2, reg1 .x10 (by decide), ha0_0]
  obtain ⟨s3, r3, pc3, hx9_3, reg3, mem3⟩ := run_ld regs (show instrMatches 2 (.LD .x9 .x10 16) = true by decide)
    pc2 (by omega) (by decide) (by rw [ha0_2]; rfl) hld1
    (accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE]))
  have ha0_3 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by rw [reg3 .x10 (by decide), ha0_2]
  obtain ⟨s4, r4, pc4, hx18_4, reg4, mem4⟩ := run_ld regs (show instrMatches 3 (.LD .x18 .x10 24) = true by decide)
    pc3 (by omega) (by decide) (by rw [ha0_3]; rfl) hld2
    (accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE]))
  have ha0_4 : s4.getReg .x10 = word DIMENSION_INPUT_BASE := by rw [reg4 .x10 (by decide), ha0_3]
  obtain ⟨s5, r5, pc5, hx19_5_raw, reg5, _⟩ := run_ld regs (show instrMatches 4 (.LD .x19 .x10 32) = true by decide)
    pc4 (by omega) (by decide) (by rw [ha0_4]; rfl) hld3
    (accessValid_of_nat (by norm_num [DIMENSION_INPUT_BASE, MEMORY_BYTES]) (by norm_num [DIMENSION_INPUT_BASE]))
  let u0 : Vec2 := ⟨basis 0 0, basis 1 0⟩
  let v0 : Vec2 := ⟨basis 0 1, basis 1 1⟩
  have ha1_5 : s5.getReg .x11 = word 0x200028 := by
    rw [reg5 _ (by decide), reg4 _ (by decide), reg3 _ (by decide), reg2, reg1 _ (by decide), ha1_0]
  have hx8_5 : s5.getReg .x8 = BitVec.ofInt 64 u0.x := by
    rw [reg5 _ (by decide), reg4 _ (by decide), reg3 _ (by decide), reg2, hx8_1]
    exact initial_entry_k2 image basis S 87967528 81863009 0 0
  have hx9_5 : s5.getReg .x9 = BitVec.ofInt 64 v0.x := by
    rw [reg5 _ (by decide), reg4 _ (by decide), hx9_3, mem2, mem1]
    exact initial_entry_k2 image basis S 87967528 81863009 0 1
  have hx18_5 : s5.getReg .x18 = BitVec.ofInt 64 u0.y := by
    rw [reg5 _ (by decide), hx18_4, mem3, mem2, mem1]
    exact initial_entry_k2 image basis S 87967528 81863009 1 0
  have hx19_5 : s5.getReg .x19 = BitVec.ofInt 64 v0.y := by
    rw [hx19_5_raw, mem4, mem3, mem2, mem1]
    exact initial_entry_k2 image basis S 87967528 81863009 1 1
  -- Entry arithmetic + packing + BLTU (5..19, 15 insns, 21 cyc -> total 20 insns, 26 cyc!)
  obtain ⟨s6, r6, pc6, hx28_6, reg6, _⟩ := run_alu regs (show instrMatches 5 (.MUL .x28 .x8 .x8) = true by decide) pc5 (by omega) rfl rfl (by decide)
  obtain ⟨s7, r7, pc7, hx29_7, reg7, _⟩ := run_alu regs (show instrMatches 6 (.MUL .x29 .x18 .x18) = true by decide) pc6 (by omega) rfl rfl (by decide)
  obtain ⟨s8, r8, pc8, hx20_8, reg8, _⟩ := run_alu regs (show instrMatches 7 (.ADD .x20 .x28 .x29) = true by decide) pc7 (by omega) rfl rfl (by decide)
  obtain ⟨s9, r9, pc9, hx28_9, reg9, _⟩ := run_alu regs (show instrMatches 8 (.MUL .x28 .x9 .x9) = true by decide) pc8 (by omega) rfl rfl (by decide)
  obtain ⟨s10, r10, pc10, hx29_10, reg10, _⟩ := run_alu regs (show instrMatches 9 (.MUL .x29 .x19 .x19) = true by decide) pc9 (by omega) rfl rfl (by decide)
  obtain ⟨s11, r11, pc11, hx21_11, reg11, _⟩ := run_alu regs (show instrMatches 10 (.ADD .x21 .x28 .x29) = true by decide) pc10 (by omega) rfl rfl (by decide)
  obtain ⟨s12, r12, pc12, hx28_12, reg12, _⟩ := run_alu regs (show instrMatches 11 (.MUL .x28 .x8 .x9) = true by decide) pc11 (by omega) rfl rfl (by decide)
  obtain ⟨s13, r13, pc13, hx29_13, reg13, _⟩ := run_alu regs (show instrMatches 12 (.MUL .x29 .x18 .x19) = true by decide) pc12 (by omega) rfl rfl (by decide)
  obtain ⟨s14, r14, pc14, hx6_14, reg14, _⟩ := run_alu regs (show instrMatches 13 (.ADD .x6 .x28 .x29) = true by decide) pc13 (by omega) rfl rfl (by decide)
  obtain ⟨s15, r15, pc15, hx6_15, reg15, _⟩ := run_alu regs (show instrMatches 14 (.SLLI .x6 .x6 1) = true by decide) pc14 (by omega) rfl rfl (by decide)
  obtain ⟨s16, r16, pc16, hx8_16, reg16, _⟩ := run_alu regs (show instrMatches 15 (.SLLI .x8 .x8 32) = true by decide) pc15 (by omega) rfl rfl (by decide)
  obtain ⟨s17, r17, pc17, hx8_17, reg17, _⟩ := run_alu regs (show instrMatches 16 (.ADD .x8 .x8 .x18) = true by decide) pc16 (by omega) rfl rfl (by decide)
  obtain ⟨s18, r18, pc18, hx9_18, reg18, _⟩ := run_alu regs (show instrMatches 17 (.SLLI .x9 .x9 32) = true by decide) pc17 (by omega) rfl rfl (by decide)
  obtain ⟨s19, r19, pc19, hx9_19, reg19, _⟩ := run_alu regs (show instrMatches 18 (.ADD .x9 .x9 .x19) = true by decide) pc18 (by omega) rfl rfl (by decide)
  obtain ⟨s20, r20, pc20, reg20, _⟩ := run_bltu regs (show instrMatches 19 (.BLTU .x21 .x20 (off13 19 32)) = true by decide) pc19 (by omega) (by omega)
  have r020 : GuardedRunsLE regs image s0 s20 20 26 :=
    (((((((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo
      r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo
      r15).thenDo r16).thenDo r17).thenDo r18).thenDo r19).thenDo r20).weaken (by decide) (by decide)
  -- Track entry register values at s19
  have hs19_nu : s19.getReg .x20 = BitVec.ofInt 64 u0.norm := by
    rw [reg19 _ (by decide), reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide),
      reg15 _ (by decide), reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide),
      reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), hx20_8,
      reg7 _ (by decide), hx28_6, hx29_7, reg6 _ (by decide), hx8_5, hx18_5,
      ofInt_mul, ofInt_mul, ofInt_add]; unfold Vec2.norm; congr 1; ring
  have hs19_nv : s19.getReg .x21 = BitVec.ofInt 64 v0.norm := by
    rw [reg19 _ (by decide), reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide),
      reg15 _ (by decide), reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide), hx21_11,
      reg10 _ (by decide), hx28_9, reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx9_5,
      hx29_10, reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx19_5,
      ofInt_mul, ofInt_mul, ofInt_add]; unfold Vec2.norm; congr 1; ring
  have hs19_d2 : s19.getReg .x6 = BitVec.ofInt 64 (2 * u0.dot v0) := by
    rw [reg19 _ (by decide), reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide), hx6_15,
      hx6_14, reg13 _ (by decide), hx28_12,
      reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx8_5,
      reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx9_5,
      hx29_13, reg12 _ (by decide), reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx18_5,
      reg12 _ (by decide), reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx19_5,
      ofInt_mul, ofInt_mul, ofInt_add]
    change BitVec.ofInt 64 (u0.x * v0.x + u0.y * v0.y) <<< (1 : Nat) = _
    rw [ofInt_slli1]; rfl
  have hs19_up : s19.getReg .x8 = BitVec.ofInt 64 (pack u0) := by
    rw [reg19 _ (by decide), reg18 _ (by decide), hx8_17, hx8_16,
      reg15 _ (by decide), reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide),
      reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx8_5,
      reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide),
      reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx18_5]
    change BitVec.ofInt 64 u0.x <<< (32 : Nat) + BitVec.ofInt 64 u0.y = _
    rw [ofInt_slli32, ofInt_add]; rfl
  have hs19_vp : s19.getReg .x9 = BitVec.ofInt 64 (pack v0) := by
    rw [hx9_19, hx9_18,
      reg17 _ (by decide), reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide),
      reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx9_5,
      reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide), reg15 _ (by decide), reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide),
      reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide), reg7 _ (by decide), reg6 _ (by decide), hx19_5]
    change BitVec.ofInt 64 v0.x <<< (32 : Nat) + BitVec.ofInt 64 v0.y = _
    rw [ofInt_slli32, ofInt_add]; rfl
  have hs19_a1 : s19.getReg .x11 = word 0x200028 := by
    rw [reg19 _ (by decide), reg18 _ (by decide), reg17 _ (by decide), reg16 _ (by decide),
      reg15 _ (by decide), reg14 _ (by decide), reg13 _ (by decide), reg12 _ (by decide),
      reg11 _ (by decide), reg10 _ (by decide), reg9 _ (by decide), reg8 _ (by decide),
      reg7 _ (by decide), reg6 _ (by decide), ha1_5]
  -- Initial lattice / norm / determinant properties
  have hu0_lat : InLattice basis (vecToFin2 u0) :=
    ⟨fun j => match j with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0, fun i => by fin_cases i <;> simp [vecToFin2, u0]⟩
  have hv0_lat : InLattice basis (vecToFin2 v0) :=
    ⟨fun j => match j with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1, fun i => by fin_cases i <;> simp [vecToFin2, v0]⟩
  have hdet0_eq : u0.det v0 = basis.det := by simp only [u0, v0, Vec2.det, Matrix.det_fin_two]; ring
  have hdet0 : |u0.det v0| = |basis.det| := congrArg abs hdet0_eq
  have hnorm_lim : ∀ j : Fin 2, (basis 0 j)^2 + (basis 1 j)^2 < 2^35 := fun j => by
    have h0 := hfit 0 j; have h1 := hfit 1 j
    have ha0 : |basis 0 j| ≤ 131071 := by rw [← Int.natCast_natAbs]; omega
    have ha1 : |basis 1 j| ≤ 131071 := by rw [← Int.natCast_natAbs]; omega
    have hs0 : (basis 0 j)^2 ≤ 131071^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha0 2
    have hs1 : (basis 1 j)^2 ≤ 131071^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
    have h35 : (2 * 131071^2 : Int) < 2^35 := by norm_num
    linarith
  have hnu0_lt : u0.norm < 2^35 := hnorm_lim 0
  have hnv0_lt : v0.norm < 2^35 := hnorm_lim 1
  have hnu0_pos : 1 ≤ u0.norm := by
    unfold Vec2.norm; by_contra hle0
    have hx : u0.x = 0 := by nlinarith [sq_nonneg u0.x, sq_nonneg u0.y]
    have hy : u0.y = 0 := by nlinarith [sq_nonneg u0.x, sq_nonneg u0.y]
    apply hdet; rw [← hdet0_eq]; unfold Vec2.det; rw [hx, hy]; ring
  have hnv0_pos : 1 ≤ v0.norm := by
    unfold Vec2.norm; by_contra hle0
    have hx : v0.x = 0 := by nlinarith [sq_nonneg v0.x, sq_nonneg v0.y]
    have hy : v0.y = 0 := by nlinarith [sq_nonneg v0.x, sq_nonneg v0.y]
    apply hdet; rw [← hdet0_eq]; unfold Vec2.det; rw [hx, hy]; ring
  have h64 : (2^35 : Int) < 2^64 := by norm_num
  have hult_init : (s19.getReg .x21).ult (s19.getReg .x20) = true ↔ v0.norm < u0.norm := by
    rw [hs19_nv, hs19_nu]; exact ofInt_ult_iff v0.norm_nonneg (by linarith) u0.norm_nonneg (by linarith)
  -- Dispatch to Phase A or Phase B and complete all ≤ 13 nonterminal rounds + terminal round (`≤ 255` cyc)!
  have hloop : ∃ (w w' : Vec2) (s_ex : State),
      GuardedRunsLE regs image s20 s_ex 172 255 ∧
      s_ex.pc = pcOf 46 ∧ s_ex.getReg .x11 = word 0x200028 ∧ s_ex.getReg .x8 = BitVec.ofInt 64 (pack w) ∧
      w.norm < 2^35 ∧ InLattice basis (vecToFin2 w) ∧ |w.det w'| = |basis.det| ∧
      w.norm ≤ w'.norm ∧ |2 * w.dot w'| ≤ w.norm := by
    by_cases hlt : v0.norm < u0.norm
    · have hbr : (s19.getReg .x21).ult (s19.getReg .x20) = true := hult_init.mpr hlt
      simp only [hbr, ↓reduceIte] at pc20
      have hinvB : PhaseInv false v0 u0 0x200028 s20 :=
        ⟨pc20, by rw [reg20, hs19_a1], by rw [reg20]; exact hs19_vp,
         by rw [reg20]; exact hs19_up,
         by rw [reg20]; exact hs19_nv, by rw [reg20]; exact hs19_nu,
         by rw [reg20, hs19_d2, Vec2.dot_comm]⟩
      have hdet_sw : v0.det u0 ≠ 0 := by rw [Vec2.det_swap, hdet0_eq]; exact neg_ne_zero.mpr hdet
      obtain ⟨w, w', s_ex, rl, rest⟩ := pingpong_rounds (regs := regs) (rem := 13) hdet hinvB hv0_lat hu0_lat
        (by rw [Vec2.det_swap, abs_neg, hdet0]) hnv0_pos (le_of_lt hlt) hnu0_lt
        (terminates_sorted_lt_14 hdet_sw (le_of_lt hlt) hnu0_lt)
      exact ⟨w, w', s_ex, rl.weaken (by decide) (by decide), rest⟩
    · have hnot : ¬ (s19.getReg .x21).ult (s19.getReg .x20) = true := by rw [hult_init]; omega
      simp only [hnot] at pc20
      have hinvA : PhaseInv true u0 v0 0x200028 s20 :=
        ⟨pc20, by rw [reg20, hs19_a1], by rw [reg20]; exact hs19_up,
         by rw [reg20]; exact hs19_vp,
         by rw [reg20]; exact hs19_nu, by rw [reg20]; exact hs19_nv,
         by rw [reg20, hs19_d2]⟩
      have hdet_nz : u0.det v0 ≠ 0 := by rw [hdet0_eq]; exact hdet
      obtain ⟨w, w', s_ex, rl, rest⟩ := pingpong_rounds (regs := regs) (rem := 13) hdet hinvA hu0_lat hv0_lat
        hdet0 hnu0_pos (by omega) hnv0_lt
        (terminates_sorted_lt_14 hdet_nz (by omega) hnv0_lt)
      exact ⟨w, w', s_ex, rl.weaken (by decide) (by decide), rest⟩
  obtain ⟨w, w', s_ex, rloop, pcex, a1ex, x8ex, hw_lt, hw_lat, hw_det, hw_le, hw_red⟩ := hloop
  -- Unpack SWAR (46..48, 3 cyc) + exit_store (49..53, 5 cyc) -> total 26 + 255 + 3 + 5 = 289 cyc!
  have ⟨hx_b, hy_b⟩ := coords_bound_of_norm_lt hw_lt
  obtain ⟨su1, ru1, pcu1, hx18_u1, regu1, _⟩ := run_alu regs (show instrMatches 46 (.ADDIW .x18 .x8 0) = true by decide) pcex (by omega) rfl rfl (by decide)
  obtain ⟨su2, ru2, pcu2, hx8_u2, regu2, _⟩ := run_alu regs (show instrMatches 47 (.SUB .x8 .x8 .x18) = true by decide) pcu1 (by omega) rfl rfl (by decide)
  obtain ⟨su3, ru3, pcu3, hx8_u3, regu3, _⟩ := run_alu regs (show instrMatches 48 (.SRAI .x8 .x8 32) = true by decide) pcu2 (by omega) rfl rfl (by decide)
  have hu1_18 : su1.getReg .x18 = BitVec.ofInt 64 w.y := by
    rw [hx18_u1, x8ex]; exact ofInt_addiw0_pack hy_b.1 hy_b.2
  have hu2_8 : su2.getReg .x8 = BitVec.ofInt 64 (w.x * (2^32 : Nat)) := by
    rw [hx8_u2, regu1 _ (by decide), x8ex, hu1_18, ofInt_sub]; unfold pack; congr 1; ring
  have hu3_8 : su3.getReg .x8 = BitVec.ofInt 64 w.x := by
    rw [hx8_u3, hu2_8]; exact ofInt_srai32 hx_b.1 hx_b.2
  have hu3_18 : su3.getReg .x18 = BitVec.ofInt 64 w.y := by
    rw [regu3 _ (by decide), regu2 _ (by decide), hu1_18]
  have hu3_a1 : su3.getReg .x11 = word 0x200028 := by
    rw [regu3 _ (by decide), regu2 _ (by decide), regu1 _ (by decide), a1ex]
  obtain ⟨fin, rstore, fecall, fx5, fx10, fm0, fm1⟩ :=
    step_exit_store (regs := regs) pcu3 hu3_a1 hu3_8 hu3_18 (by decide) (by norm_num [MEMORY_BYTES]) hst0 hst1
  have htot : GuardedRunsLE regs image s0 fin 199 288 :=
    (((r020.thenDo rloop).thenDo ((ru1.thenDo ru2).thenDo ru3)).thenDo rstore).weaken (by decide) (by decide)
  obtain ⟨hexit, hstate, hcyc⟩ := htot.halt_success (fuel := W) fecall fx5 fx10 (by omega)
  refine ⟨hexit, ?_, by omega⟩
  have hdec : riscvDimensionOutput 2 2 87967528 81863009 (execute image W s0 (some regs)).state =
      vecToFin2 w := by
    funext i; fin_cases i
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, Nat.mul_zero,
        hout, hstate, vecToFin2]
      rw [fm0]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero,
        hout, hstate, vecToFin2]
      rw [fm1]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  rw [hdec]
  exact reduced_short basis w w' hw_det hdet hw_lat hw_le hw_red

end HermiteSVP.PingPong54
