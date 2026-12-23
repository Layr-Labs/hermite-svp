import Submission.Base

/-!
# The squared-norm subroutine (indices 6–26)

`NORM` is the only subroutine in the image. Entered with

* `x1`  = return address,
* `x6`  = `ebase`,
* `x7`  = `8k`,
* `x12` = `k`,
* `x13`, `x14`, `x15` = `8r`, `8s`, `8t` (byte offsets of three columns),
* `x16`, `x17` = `i`, `j`,
* `x24` = store flag,

it leaves `x18 = Σ_{m<k} (B[m][r] + i·B[m][s] + j·B[m][t])²` and, when the flag
is nonzero, overwrites column `r` with that combination. It clobbers only
`x18`–`x23` and `x25`, and costs `4 + 19k` cycles (`4 + 20k` when storing).
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace HermiteSVP.Greedy

open Riscv RiscvCandidate RiscvZkvm.Rv64 HermiteSVP.Starter HermiteSVP.GreedyBits

attribute [local simp] MachineState.getReg_setReg_ne MachineState.getReg_setReg_eq

@[simp] theorem signExtend12_zero : signExtend12 0#12 = 0#64 := rfl

@[simp] theorem getReg_setMem {st : MachineState} {a v : BitVec 64} {rg : Reg} :
    (st.setMem a v).getReg rg = st.getReg rg := by cases rg <;> rfl

/-- Registers the subroutine never writes. -/
def NormSafe (rg : Reg) : Prop :=
  rg ≠ .x18 ∧ rg ≠ .x19 ∧ rg ≠ .x20 ∧ rg ≠ .x21 ∧ rg ≠ .x22 ∧ rg ≠ .x23 ∧ rg ≠ .x25

/-- The combination the subroutine forms in row `m`. -/
def comb (M : Nat → Nat → Int) (i j : Int) (r s t m : Nat) : Int :=
  M m r + M m s * i + M m t * j

/-- Working memory after the first `m` rows of column `r` have been rewritten. -/
def normMem (M : Nat → Nat → Int) (fl i j : Int) (r s t : Nat) (m : Nat) :
    Nat → Nat → Int :=
  fun m' c => if fl ≠ 0 ∧ c = r ∧ m' < m then comb M i j r s t m' else M m' c

/-- The accumulator after `m` rows. -/
def normAcc (M : Nat → Nat → Int) (i j : Int) (r s t : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => normAcc M i j r s t m + comb M i j r s t m * comb M i j r s t m

/-- Extra step charged on the storing path. -/
def nb (fl : Int) : Nat := if fl = 0 then 0 else 1

theorem normMem_off {M : Nat → Nat → Int} {fl i j : Int} {r s t m m' c : Nat}
    (h : fl ≠ 0 → c ≠ r) : normMem M fl i j r s t m m' c = M m' c := by
  simp only [normMem]
  split
  · next hc => exact absurd hc.2.1 (h hc.1)
  · rfl

theorem normMem_self {M : Nat → Nat → Int} {fl i j : Int} {r s t m : Nat} :
    normMem M fl i j r s t m m r = M m r := by
  simp only [normMem]
  split
  · next hc => omega
  · rfl

theorem normMem_zero {M : Nat → Nat → Int} {fl i j : Int} {r s t m' c : Nat} :
    normMem M fl i j r s t 0 m' c = M m' c := by
  simp only [normMem]
  split
  · next hc => omega
  · rfl

theorem entryAddr_inj {k m c m' c' : Nat} (hk : 0 < k) (hc : c < k) (hc' : c' < k)
    (h : entryAddr k m c = entryAddr k m' c') : m = m' ∧ c = c' := by
  simp only [entryAddr] at h
  have h2 : k * m + c = k * m' + c' := by
    have : m * k + c = m' * k + c' := by omega
    calc k * m + c = m * k + c := by rw [Nat.mul_comm]
      _ = m' * k + c' := this
      _ = k * m' + c' := by rw [Nat.mul_comm]
  have hd : m = m' := by
    have e1 : (k * m + c) / k = m := by
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hc, Nat.add_zero]
    have e2 : (k * m' + c') / k = m' := by
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hc', Nat.add_zero]
    rw [← e1, ← e2, h2]
  refine ⟨hd, ?_⟩
  subst hd
  omega

/-- Everything fixed for the duration of one call. -/
structure NormCfg (p k S a b : Nat) (regions : MemoryRegions) (vs : Reg → BitVec 64)
    (fl i j : Int) (r s t : Nat) : Prop where
  hp : p ≤ 4
  hk0 : 0 < k
  hk : k ≤ 3
  hreg : regions = dimensionRegions p k image S a b
  hr : r < k
  hs : s < k
  ht : t < k
  hfl : fl = 0 ∨ fl = 1
  hsr : fl ≠ 0 → s ≠ r
  htr : fl ≠ 0 → t ≠ r
  v6 : vs .x6 = word ebase
  v7 : vs .x7 = val (8 * (k : Int))
  v12 : vs .x12 = val (k : Int)
  v13 : vs .x13 = val (8 * (r : Int))
  v14 : vs .x14 = val (8 * (s : Int))
  v15 : vs .x15 = val (8 * (t : Int))
  v16 : vs .x16 = val i
  v17 : vs .x17 = val j
  v24 : vs .x24 = val fl

/-- State inside the subroutine at image index `idx`, having folded `m` rows. -/
structure AtNorm (idx k : Nat) (vs : Reg → BitVec 64) (M : Nat → Nat → Int)
    (fl i j : Int) (r s t : Nat) (acc : Int) (m : Nat) (st : State) : Prop where
  pc : st.pc = word (4096 + 4 * idx)
  pres : ∀ rg, NormSafe rg → st.getReg rg = vs rg
  r18 : st.getReg .x18 = val acc
  r19 : st.getReg .x19 = val ((ebase : Int) + 8 * (k : Int) * (m : Int))
  r20 : st.getReg .x20 = val (m : Int)
  mem : ∀ m' c, m' < k → c < k →
    st.getMem (word (entryAddr k m' c)) = val (normMem M fl i j r s t m m' c)

/-- A doubleword load through a register holding a basis-entry address. -/
theorem ld0_ok (st : State) (rd rb : Reg) (A : Nat)
    (hr : st.getReg rb = word A) (hok : accessValid (word A) 8 = true) :
    ordinaryStep st (.base (.LD rd rb 0)) = some (execInstrBr st (.LD rd rb 0)) := by
  have hv : memoryArgumentsValid st (.LD rd rb 0) = true := by
    show accessValid (st.getReg rb + signExtend12 0) 8 = true
    rw [hr]; simpa using hok
  show (if memoryArgumentsValid st (.LD rd rb 0) then _ else _) = _
  rw [hv]; rfl

theorem sd0_ok (st : State) (rb rs : Reg) (A : Nat)
    (hr : st.getReg rb = word A) (hok : accessValid (word A) 8 = true) :
    ordinaryStep st (.base (.SD rb rs 0)) = some (execInstrBr st (.SD rb rs 0)) := by
  have hv : memoryArgumentsValid st (.SD rb rs 0) = true := by
    show accessValid (st.getReg rb + signExtend12 0) 8 = true
    rw [hr]; simpa using hok
  show (if memoryArgumentsValid st (.SD rb rs 0) then _ else _) = _
  rw [hv]; rfl

theorem ld0_allowed {p k m c S a b : Nat} {regions : MemoryRegions} (st : State)
    (rd rb : Reg) (hr : st.getReg rb = word (entryAddr k m c))
    (hreg : regions = dimensionRegions p k image S a b)
    (hp : p ≤ 4) (hk : k ≤ 3) (hm : m < k) (hc : c < k) :
    instructionMemoryAllowed (some regions) image st (.base (.LD rd rb 0)) = true := by
  show regions.permits image (st.getReg rb + signExtend12 0).toNat 8 false = true
  rw [hr]
  simpa using entry_permits (p := p) (k := k) (m := m) (c := c) false hreg hp hk hm hc

theorem sd0_allowed {p k m c S a b : Nat} {regions : MemoryRegions} (st : State)
    (rb rs : Reg) (hr : st.getReg rb = word (entryAddr k m c))
    (hreg : regions = dimensionRegions p k image S a b)
    (hp : p ≤ 4) (hk : k ≤ 3) (hm : m < k) (hc : c < k) :
    instructionMemoryAllowed (some regions) image st (.base (.SD rb rs 0)) = true := by
  show regions.permits image (st.getReg rb + signExtend12 0).toNat 8 true = true
  rw [hr]
  simpa using entry_permits (p := p) (k := k) (m := m) (c := c) true hreg hp hk hm hc

/-- Shape of every non-branching instruction in the subroutine: one register
written, the program counter advanced. -/
def WroteReg (s next : State) (d : Reg) (v : BitVec 64) : Prop :=
  next = (s.setReg d v).setPC (s.pc + 4)

theorem WroteReg.pc {s next : State} {d : Reg} {v : BitVec 64}
    (h : WroteReg s next d v) : next.pc = s.pc + 4 := by rw [h]; rfl

theorem WroteReg.eq {s next : State} {d : Reg} {v : BitVec 64}
    (h : WroteReg s next d v) (hd : d ≠ .x0) : next.getReg d = v := by
  rw [h]; simpa using MachineState.getReg_setReg_eq hd

theorem WroteReg.ne {s next : State} {d : Reg} {v : BitVec 64}
    (h : WroteReg s next d v) {rg : Reg} (hr : d ≠ rg) :
    next.getReg rg = s.getReg rg := by
  rw [h]; simpa using MachineState.getReg_setReg_ne s d rg v hr

theorem WroteReg.mem {s next : State} {d : Reg} {v : BitVec 64}
    (h : WroteReg s next d v) (a : BitVec 64) : next.getMem a = s.getMem a := by
  rw [h]; simp

theorem safe1 : NormSafe .x1 := by unfold NormSafe; exact ⟨by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩
theorem safe6 : NormSafe .x6 := by unfold NormSafe; exact ⟨by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩
theorem safe7 : NormSafe .x7 := by unfold NormSafe; exact ⟨by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩
theorem safe12 : NormSafe .x12 := by unfold NormSafe; exact ⟨by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩
theorem safe13 : NormSafe .x13 := by unfold NormSafe; exact ⟨by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩
theorem safe14 : NormSafe .x14 := by unfold NormSafe; exact ⟨by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩
theorem safe15 : NormSafe .x15 := by unfold NormSafe; exact ⟨by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩
theorem safe16 : NormSafe .x16 := by unfold NormSafe; exact ⟨by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩
theorem safe17 : NormSafe .x17 := by unfold NormSafe; exact ⟨by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩
theorem safe24 : NormSafe .x24 := by unfold NormSafe; exact ⟨by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩

theorem addr_plus_zero (A : Nat) : (word A + signExtend12 0 : BitVec 64) = word A := by simp

/-- Indices 19–20: skip or perform the write-back of column `r`, row `m`. -/
theorem store_phase {p k S a b m : Nat} {regions : MemoryRegions}
    {vs : Reg → BitVec 64} {fl i j : Int} {r s t : Nat} {M : Nat → Nat → Int}
    (cfg : NormCfg p k S a b regions vs fl i j r s t) (hm : m < k) (st : State)
    (hpc : st.pc = word (4096 + 4 * 19))
    (h24 : st.getReg .x24 = val fl)
    (h25 : st.getReg .x25 = word (entryAddr k m r))
    (h21 : st.getReg .x21 = val (comb M i j r s t m))
    (hmem : ∀ m' c, m' < k → c < k →
      st.getMem (word (entryAddr k m' c)) = val (normMem M fl i j r s t m m' c)) :
    ∃ f : State, GuardedRuns regions image st f (1 + nb fl) (1 + nb fl) ∧
      f.pc = word (4096 + 4 * 21) ∧
      (∀ rg, f.getReg rg = st.getReg rg) ∧
      (∀ m' c, m' < k → c < k →
        f.getMem (word (entryAddr k m' c)) = val (normMem M fl i j r s t (m + 1) m' c)) := by
  have hzero : st.getReg .x0 = 0 := rfl
  rcases cfg.hfl with hf | hf
  · -- flag clear: the branch is taken and memory is untouched
    subst hf
    have htaken : (st.getReg .x24 == st.getReg .x0) = true := by
      simp [h24, hzero]
    have hw0 : execInstrBr st (.BEQ .x24 .x0 8) = st.setPC (st.pc + signExtend13 8) := by
      show (if (st.getReg .x24 == st.getReg .x0) = true then _ else _) = _
      rw [if_pos htaken]
    refine ⟨execInstrBr st (.BEQ .x24 .x0 8), ?_, ?_, ?_, ?_⟩
    · have g : GuardedRuns regions image st (execInstrBr st (.BEQ .x24 .x0 8)) 1 1 :=
        GuardedRuns.ordinary
          (fetch_of_code image st 19 (.base (.BEQ .x24 .x0 8)) (by decide) hpc rfl) rfl rfl
      simpa [nb] using g
    · rw [hw0]; show st.pc + signExtend13 8 = _; rw [hpc]; rfl
    · intro rg; rw [hw0]; simp
    · intro m' c hm' hc
      rw [hw0]
      simp only [MachineState.getMem_setPC]
      rw [hmem m' c hm' hc, normMem_off (fun h => absurd rfl h),
        normMem_off (fun h => absurd rfl h)]
  · -- flag set: fall through and store the combination
    subst hf
    have hnot : ¬ ((st.getReg .x24 == st.getReg .x0) = true) := by
      simp [h24, hzero]
    have hw1 : execInstrBr st (.BEQ .x24 .x0 8) = st.setPC (st.pc + 4) := by
      show (if (st.getReg .x24 == st.getReg .x0) = true then _ else _) = _
      rw [if_neg hnot]
    have q1 : (execInstrBr st (.BEQ .x24 .x0 8)).pc = word (4096 + 4 * 20) := by
      rw [hw1]; show st.pc + 4 = _; rw [hpc]; rfl
    have r25 : (execInstrBr st (.BEQ .x24 .x0 8)).getReg .x25 = word (entryAddr k m r) := by
      rw [hw1]; simpa using h25
    have r21 : (execInstrBr st (.BEQ .x24 .x0 8)).getReg .x21
        = val (comb M i j r s t m) := by
      rw [hw1]; simpa using h21
    have hacc := entry_accessValid k m r cfg.hk hm cfg.hr
    have hw2 : execInstrBr (execInstrBr st (.BEQ .x24 .x0 8)) (.SD .x25 .x21 0)
        = (((execInstrBr st (.BEQ .x24 .x0 8)).setMem
              ((execInstrBr st (.BEQ .x24 .x0 8)).getReg .x25 + signExtend12 0)
              ((execInstrBr st (.BEQ .x24 .x0 8)).getReg .x21)).setPC
            ((execInstrBr st (.BEQ .x24 .x0 8)).pc + 4)) := rfl
    have haddr : (execInstrBr st (.BEQ .x24 .x0 8)).getReg .x25 + signExtend12 0
        = word (entryAddr k m r) := by rw [r25]; simp
    refine ⟨execInstrBr (execInstrBr st (.BEQ .x24 .x0 8)) (.SD .x25 .x21 0), ?_, ?_, ?_, ?_⟩
    · have g1 : GuardedRuns regions image st (execInstrBr st (.BEQ .x24 .x0 8)) 1 1 :=
        GuardedRuns.ordinary
          (fetch_of_code image st 19 (.base (.BEQ .x24 .x0 8)) (by decide) hpc rfl) rfl rfl
      have g2 : GuardedRuns regions image (execInstrBr st (.BEQ .x24 .x0 8))
          (execInstrBr (execInstrBr st (.BEQ .x24 .x0 8)) (.SD .x25 .x21 0)) 1 1 :=
        GuardedRuns.ordinary
          (fetch_of_code image _ 20 (.base (.SD .x25 .x21 0)) (by decide) q1 rfl)
          (sd0_allowed _ .x25 .x21 r25 cfg.hreg cfg.hp cfg.hk hm cfg.hr)
          (sd0_ok _ .x25 .x21 _ r25 hacc)
      simpa [nb] using g1.thenDo g2
    · rw [hw2]
      show (execInstrBr st (.BEQ .x24 .x0 8)).pc + 4 = _
      rw [q1]; rfl
    · intro rg; rw [hw2, hw1]; simp
    · intro m' c hm' hc
      rw [hw2]
      simp only [MachineState.getMem_setPC]
      rw [haddr, r21]
      by_cases heq : (word (entryAddr k m' c) : BitVec 64) = word (entryAddr k m r)
      · have hA := congrArg BitVec.toNat heq
        rw [toNat_word (entryAddr_lt k m' c cfg.hk hm' hc),
          toNat_word (entryAddr_lt k m r cfg.hk hm cfg.hr)] at hA
        obtain ⟨hm'm, hcr⟩ := entryAddr_inj cfg.hk0 hc cfg.hr hA
        rw [heq, MachineState.getMem_setMem_eq]
        congr 1
        have hcond : ((1 : Int) ≠ 0 ∧ c = r ∧ m' < m + 1) := ⟨by decide, hcr, by omega⟩
        rw [normMem, if_pos hcond, hm'm]
      · rw [MachineState.getMem_setMem_ne heq, hw1]
        simp only [MachineState.getMem_setPC]
        rw [hmem m' c hm' hc]
        have hne : ¬ (c = r ∧ m' = m) := by
          rintro ⟨rfl, rfl⟩; exact heq rfl
        congr 1
        simp only [normMem]
        by_cases hc2 : c = r
        · have hm2 : m' ≠ m := fun h => hne ⟨hc2, h⟩
          have hiff : (m' < m + 1) ↔ (m' < m) := by omega
          simp only [hiff]
        · simp [hc2]

/-- One trip of the inner loop, indices 9–24: fold row `m` into the accumulator
and advance the row pointer. -/
theorem body_step {p k S a b m : Nat} {regions : MemoryRegions}
    {vs : Reg → BitVec 64} {fl i j : Int} {r s t : Nat} {M : Nat → Nat → Int} {acc : Int}
    (cfg : NormCfg p k S a b regions vs fl i j r s t) (hm : m < k) {st : State}
    (inv : AtNorm 9 k vs M fl i j r s t acc m st) :
    ∃ f : State, GuardedRuns regions image st f (15 + nb fl) (18 + nb fl) ∧
      AtNorm 25 k vs M fl i j r s t
        (acc + comb M i j r s t m * comb M i j r s t m) (m + 1) f := by
  have hAr := entry_accessValid k m r cfg.hk hm cfg.hr
  have hAs := entry_accessValid k m s cfg.hk hm cfg.hs
  have hAt := entry_accessValid k m t cfg.hk hm cfg.ht
  set u1 : State := execInstrBr st (.ADD .x25 .x19 .x13) with hu1
  set u2 : State := execInstrBr u1 (.LD .x21 .x25 0) with hu2
  set u3 : State := execInstrBr u2 (.ADD .x22 .x19 .x14) with hu3
  set u4 : State := execInstrBr u3 (.LD .x22 .x22 0) with hu4
  set u5 : State := execInstrBr u4 (.ADD .x23 .x19 .x15) with hu5
  set u6 : State := execInstrBr u5 (.LD .x23 .x23 0) with hu6
  set u7 : State := execInstrBr u6 (.MUL .x22 .x22 .x16) with hu7
  set u8 : State := execInstrBr u7 (.MUL .x23 .x23 .x17) with hu8
  set u9 : State := execInstrBr u8 (.ADD .x21 .x21 .x22) with hu9
  set u10 : State := execInstrBr u9 (.ADD .x21 .x21 .x23) with hu10
  have h1 : WroteReg st u1 .x25 (st.getReg .x19 + st.getReg .x13) := hu1
  have h2 : WroteReg u1 u2 .x21 (u1.getMem (u1.getReg .x25 + signExtend12 0)) := hu2
  have h3 : WroteReg u2 u3 .x22 (u2.getReg .x19 + u2.getReg .x14) := hu3
  have h4 : WroteReg u3 u4 .x22 (u3.getMem (u3.getReg .x22 + signExtend12 0)) := hu4
  have h5 : WroteReg u4 u5 .x23 (u4.getReg .x19 + u4.getReg .x15) := hu5
  have h6 : WroteReg u5 u6 .x23 (u5.getMem (u5.getReg .x23 + signExtend12 0)) := hu6
  have h7 : WroteReg u6 u7 .x22 (u6.getReg .x22 * u6.getReg .x16) := hu7
  have h8 : WroteReg u7 u8 .x23 (u7.getReg .x23 * u7.getReg .x17) := hu8
  have h9 : WroteReg u8 u9 .x21 (u8.getReg .x21 + u8.getReg .x22) := hu9
  have h10 : WroteReg u9 u10 .x21 (u9.getReg .x21 + u9.getReg .x23) := hu10
  -- program counters
  have p1 : u1.pc = word (4096 + 4 * 10) := by rw [h1.pc, inv.pc]; rfl
  have p2 : u2.pc = word (4096 + 4 * 11) := by rw [h2.pc, p1]; rfl
  have p3 : u3.pc = word (4096 + 4 * 12) := by rw [h3.pc, p2]; rfl
  have p4 : u4.pc = word (4096 + 4 * 13) := by rw [h4.pc, p3]; rfl
  have p5 : u5.pc = word (4096 + 4 * 14) := by rw [h5.pc, p4]; rfl
  have p6 : u6.pc = word (4096 + 4 * 15) := by rw [h6.pc, p5]; rfl
  have p7 : u7.pc = word (4096 + 4 * 16) := by rw [h7.pc, p6]; rfl
  have p8 : u8.pc = word (4096 + 4 * 17) := by rw [h8.pc, p7]; rfl
  have p9 : u9.pc = word (4096 + 4 * 18) := by rw [h9.pc, p8]; rfl
  have p10 : u10.pc = word (4096 + 4 * 19) := by rw [h10.pc, p9]; rfl
  -- values
  have v13 : st.getReg .x13 = val (8 * (r : Int)) := (inv.pres .x13 safe13).trans cfg.v13
  have a1 : u1.getReg .x25 = word (entryAddr k m r) := by
    rw [h1.eq (by decide), inv.r19, v13, ← BitVec.ofInt_add, entryAddr_cast]
    simp
  have m1 : u1.getMem (word (entryAddr k m r)) = val (M m r) := by
    rw [h1.mem, inv.mem m r hm cfg.hr, normMem_self]
  have a2 : u2.getReg .x21 = val (M m r) := by
    rw [h2.eq (by decide), a1, addr_plus_zero, m1]
  have v19_2 : u2.getReg .x19 = val ((ebase : Int) + 8 * (k : Int) * (m : Int)) := by
    rw [h2.ne (by decide), h1.ne (by decide), inv.r19]
  have v14_2 : u2.getReg .x14 = val (8 * (s : Int)) := by
    rw [h2.ne (by decide), h1.ne (by decide), inv.pres .x14 safe14, cfg.v14]
  have a3 : u3.getReg .x22 = word (entryAddr k m s) := by
    rw [h3.eq (by decide), v19_2, v14_2, ← BitVec.ofInt_add, entryAddr_cast]
    simp
  have m3 : u3.getMem (word (entryAddr k m s)) = val (M m s) := by
    rw [h3.mem, h2.mem, h1.mem, inv.mem m s hm cfg.hs, normMem_off cfg.hsr]
  have a4 : u4.getReg .x22 = val (M m s) := by
    rw [h4.eq (by decide), a3, addr_plus_zero, m3]
  have v19_4 : u4.getReg .x19 = val ((ebase : Int) + 8 * (k : Int) * (m : Int)) := by
    rw [h4.ne (by decide), h3.ne (by decide), v19_2]
  have v15_4 : u4.getReg .x15 = val (8 * (t : Int)) := by
    rw [h4.ne (by decide), h3.ne (by decide), h2.ne (by decide), h1.ne (by decide),
      inv.pres .x15 safe15, cfg.v15]
  have a5 : u5.getReg .x23 = word (entryAddr k m t) := by
    rw [h5.eq (by decide), v19_4, v15_4, ← BitVec.ofInt_add, entryAddr_cast]
    simp
  have m5 : u5.getMem (word (entryAddr k m t)) = val (M m t) := by
    rw [h5.mem, h4.mem, h3.mem, h2.mem, h1.mem, inv.mem m t hm cfg.ht, normMem_off cfg.htr]
  have a6 : u6.getReg .x23 = val (M m t) := by
    rw [h6.eq (by decide), a5, addr_plus_zero, m5]
  have v22_6 : u6.getReg .x22 = val (M m s) := by
    rw [h6.ne (by decide), h5.ne (by decide), a4]
  have v16_6 : u6.getReg .x16 = val i := by
    rw [h6.ne (by decide), h5.ne (by decide), h4.ne (by decide), h3.ne (by decide),
      h2.ne (by decide), h1.ne (by decide), inv.pres .x16 safe16, cfg.v16]
  have a7 : u7.getReg .x22 = val (M m s * i) := by
    rw [h7.eq (by decide), v22_6, v16_6, ← BitVec.ofInt_mul]
  have v23_7 : u7.getReg .x23 = val (M m t) := by rw [h7.ne (by decide), a6]
  have v17_7 : u7.getReg .x17 = val j := by
    rw [h7.ne (by decide), h6.ne (by decide), h5.ne (by decide), h4.ne (by decide),
      h3.ne (by decide), h2.ne (by decide), h1.ne (by decide), inv.pres .x17 safe17, cfg.v17]
  have a8 : u8.getReg .x23 = val (M m t * j) := by
    rw [h8.eq (by decide), v23_7, v17_7, ← BitVec.ofInt_mul]
  have v21_8 : u8.getReg .x21 = val (M m r) := by
    rw [h8.ne (by decide), h7.ne (by decide), h6.ne (by decide), h5.ne (by decide),
      h4.ne (by decide), h3.ne (by decide), a2]
  have v22_8 : u8.getReg .x22 = val (M m s * i) := by rw [h8.ne (by decide), a7]
  have a9 : u9.getReg .x21 = val (M m r + M m s * i) := by
    rw [h9.eq (by decide), v21_8, v22_8, ← BitVec.ofInt_add]
  have v23_9 : u9.getReg .x23 = val (M m t * j) := by rw [h9.ne (by decide), a8]
  have a10 : u10.getReg .x21 = val (comb M i j r s t m) := by
    rw [h10.eq (by decide), a9, v23_9, ← BitVec.ofInt_add]; rfl
  have a10' : u10.getReg .x25 = word (entryAddr k m r) := by
    rw [h10.ne (by decide), h9.ne (by decide), h8.ne (by decide), h7.ne (by decide),
      h6.ne (by decide), h5.ne (by decide), h4.ne (by decide), h3.ne (by decide),
      h2.ne (by decide), a1]
  have v24_10 : u10.getReg .x24 = val fl := by
    rw [h10.ne (by decide), h9.ne (by decide), h8.ne (by decide), h7.ne (by decide),
      h6.ne (by decide), h5.ne (by decide), h4.ne (by decide), h3.ne (by decide),
      h2.ne (by decide), h1.ne (by decide), inv.pres .x24 safe24, cfg.v24]
  have v18_10 : u10.getReg .x18 = val acc := by
    rw [h10.ne (by decide), h9.ne (by decide), h8.ne (by decide), h7.ne (by decide),
      h6.ne (by decide), h5.ne (by decide), h4.ne (by decide), h3.ne (by decide),
      h2.ne (by decide), h1.ne (by decide), inv.r18]
  have v19_10 : u10.getReg .x19 = val ((ebase : Int) + 8 * (k : Int) * (m : Int)) := by
    rw [h10.ne (by decide), h9.ne (by decide), h8.ne (by decide), h7.ne (by decide),
      h6.ne (by decide), h5.ne (by decide), v19_4]
  have v20_10 : u10.getReg .x20 = val (m : Int) := by
    rw [h10.ne (by decide), h9.ne (by decide), h8.ne (by decide), h7.ne (by decide),
      h6.ne (by decide), h5.ne (by decide), h4.ne (by decide), h3.ne (by decide),
      h2.ne (by decide), h1.ne (by decide), inv.r20]
  have v7_10 : u10.getReg .x7 = vs .x7 := by
    rw [h10.ne (by decide), h9.ne (by decide), h8.ne (by decide), h7.ne (by decide),
      h6.ne (by decide), h5.ne (by decide), h4.ne (by decide), h3.ne (by decide),
      h2.ne (by decide), h1.ne (by decide), inv.pres .x7 safe7]
  have mem10 : ∀ m' c, m' < k → c < k →
      u10.getMem (word (entryAddr k m' c)) = val (normMem M fl i j r s t m m' c) := by
    intro m' c hm' hc
    rw [h10.mem, h9.mem, h8.mem, h7.mem, h6.mem, h5.mem, h4.mem, h3.mem, h2.mem, h1.mem]
    exact inv.mem m' c hm' hc
  have pres10 : ∀ rg, NormSafe rg → u10.getReg rg = vs rg := by
    intro rg hrg
    obtain ⟨hs18, hs19, hs20, hs21, hs22, hs23, hs25⟩ := hrg
    rw [h10.ne (Ne.symm hs21), h9.ne (Ne.symm hs21), h8.ne (Ne.symm hs23),
      h7.ne (Ne.symm hs22), h6.ne (Ne.symm hs23), h5.ne (Ne.symm hs23),
      h4.ne (Ne.symm hs22), h3.ne (Ne.symm hs22), h2.ne (Ne.symm hs21),
      h1.ne (Ne.symm hs25)]
    exact inv.pres rg ⟨hs18, hs19, hs20, hs21, hs22, hs23, hs25⟩
  -- the ten leading instructions
  have g1 : GuardedRuns regions image st u1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image st 9 (.base (.ADD .x25 .x19 .x13))
      (by decide) inv.pc rfl) rfl rfl
  have g2 : GuardedRuns regions image u1 u2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u1 10 (.base (.LD .x21 .x25 0))
      (by decide) p1 rfl)
      (ld0_allowed u1 .x21 .x25 a1 cfg.hreg cfg.hp cfg.hk hm cfg.hr)
      (ld0_ok u1 .x21 .x25 _ a1 hAr)
  have g3 : GuardedRuns regions image u2 u3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u2 11 (.base (.ADD .x22 .x19 .x14))
      (by decide) p2 rfl) rfl rfl
  have g4 : GuardedRuns regions image u3 u4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u3 12 (.base (.LD .x22 .x22 0))
      (by decide) p3 rfl)
      (ld0_allowed u3 .x22 .x22 a3 cfg.hreg cfg.hp cfg.hk hm cfg.hs)
      (ld0_ok u3 .x22 .x22 _ a3 hAs)
  have g5 : GuardedRuns regions image u4 u5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u4 13 (.base (.ADD .x23 .x19 .x15))
      (by decide) p4 rfl) rfl rfl
  have g6 : GuardedRuns regions image u5 u6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u5 14 (.base (.LD .x23 .x23 0))
      (by decide) p5 rfl)
      (ld0_allowed u5 .x23 .x23 a5 cfg.hreg cfg.hp cfg.hk hm cfg.ht)
      (ld0_ok u5 .x23 .x23 _ a5 hAt)
  have g7 : GuardedRuns regions image u6 u7 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image u6 15 (.base (.MUL .x22 .x22 .x16))
      (by decide) p6 rfl) rfl rfl
  have g8 : GuardedRuns regions image u7 u8 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image u7 16 (.base (.MUL .x23 .x23 .x17))
      (by decide) p7 rfl) rfl rfl
  have g9 : GuardedRuns regions image u8 u9 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u8 17 (.base (.ADD .x21 .x21 .x22))
      (by decide) p8 rfl) rfl rfl
  have g10 : GuardedRuns regions image u9 u10 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u9 18 (.base (.ADD .x21 .x21 .x23))
      (by decide) p9 rfl) rfl rfl
  have ghead : GuardedRuns regions image st u10 10 12 := by
    have := g1.thenDo (g2.thenDo (g3.thenDo (g4.thenDo (g5.thenDo
      (g6.thenDo (g7.thenDo (g8.thenDo (g9.thenDo g10))))))))
    simpa using this
  -- the write-back phase
  obtain ⟨w, gw, qw, presw, memw⟩ :=
    store_phase cfg hm u10 p10 v24_10 a10' a10 mem10
  -- the trailing four instructions
  set w1 : State := execInstrBr w (.MUL .x21 .x21 .x21) with hw1
  set w2 : State := execInstrBr w1 (.ADD .x18 .x18 .x21) with hw2
  set w3 : State := execInstrBr w2 (.ADD .x19 .x19 .x7) with hw3
  set w4 : State := execInstrBr w3 (.ADDI .x20 .x20 1) with hw4
  have k1 : WroteReg w w1 .x21 (w.getReg .x21 * w.getReg .x21) := hw1
  have k2 : WroteReg w1 w2 .x18 (w1.getReg .x18 + w1.getReg .x21) := hw2
  have k3 : WroteReg w2 w3 .x19 (w2.getReg .x19 + w2.getReg .x7) := hw3
  have k4 : WroteReg w3 w4 .x20 (w3.getReg .x20 + signExtend12 1) := hw4
  have q1 : w1.pc = word (4096 + 4 * 22) := by rw [k1.pc, qw]; rfl
  have q2 : w2.pc = word (4096 + 4 * 23) := by rw [k2.pc, q1]; rfl
  have q3 : w3.pc = word (4096 + 4 * 24) := by rw [k3.pc, q2]; rfl
  have q4 : w4.pc = word (4096 + 4 * 25) := by rw [k4.pc, q3]; rfl
  have b1 : w1.getReg .x21 = val (comb M i j r s t m * comb M i j r s t m) := by
    rw [k1.eq (by decide), presw, a10, ← BitVec.ofInt_mul]
  have b18 : w1.getReg .x18 = val acc := by rw [k1.ne (by decide), presw, v18_10]
  have b2 : w2.getReg .x18 = val (acc + comb M i j r s t m * comb M i j r s t m) := by
    rw [k2.eq (by decide), b18, b1, ← BitVec.ofInt_add]
  have b19 : w2.getReg .x19 = val ((ebase : Int) + 8 * (k : Int) * (m : Int)) := by
    rw [k2.ne (by decide), k1.ne (by decide), presw, v19_10]
  have b7 : w2.getReg .x7 = val (8 * (k : Int)) := by
    rw [k2.ne (by decide), k1.ne (by decide), presw, v7_10, cfg.v7]
  have b3 : w3.getReg .x19
      = val ((ebase : Int) + 8 * (k : Int) * ((m + 1 : Nat) : Int)) := by
    rw [k3.eq (by decide), b19, b7, ← BitVec.ofInt_add]
    congr 1
    push_cast
    ring
  have b20 : w3.getReg .x20 = val (m : Int) := by
    rw [k3.ne (by decide), k2.ne (by decide), k1.ne (by decide), presw, v20_10]
  have b4 : w4.getReg .x20 = val ((m + 1 : Nat) : Int) := by
    rw [k4.eq (by decide), b20]
    show val (m : Int) + 1#64 = _
    rw [show (1#64 : BitVec 64) = val 1 from rfl, ← BitVec.ofInt_add]
    congr 1
  have gtail : GuardedRuns regions image w w4 4 5 := by
    have t1 : GuardedRuns regions image w w1 1 2 :=
      GuardedRuns.ordinary (fetch_of_code image w 21 (.base (.MUL .x21 .x21 .x21))
        (by decide) qw rfl) rfl rfl
    have t2 : GuardedRuns regions image w1 w2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image w1 22 (.base (.ADD .x18 .x18 .x21))
        (by decide) q1 rfl) rfl rfl
    have t3 : GuardedRuns regions image w2 w3 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image w2 23 (.base (.ADD .x19 .x19 .x7))
        (by decide) q2 rfl) rfl rfl
    have t4 : GuardedRuns regions image w3 w4 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image w3 24 (.base (.ADDI .x20 .x20 1))
        (by decide) q3 rfl) rfl rfl
    simpa using t1.thenDo (t2.thenDo (t3.thenDo t4))
  refine ⟨w4, ?_, ?_, ?_, b2, b3, b4, ?_⟩
  · have gall := ghead.thenDo (gw.thenDo gtail)
    have e1 : 10 + ((1 + nb fl) + 4) = 15 + nb fl := by omega
    have e2 : 12 + ((1 + nb fl) + 5) = 18 + nb fl := by omega
    rw [e1, e2] at gall
    exact gall
  · exact q4
  · intro rg hrg
    obtain ⟨hs18, hs19, hs20, hs21, hs22, hs23, hs25⟩ := hrg
    rw [k4.ne (Ne.symm hs20), k3.ne (Ne.symm hs19), k2.ne (Ne.symm hs18),
      k1.ne (Ne.symm hs21), presw]
    exact pres10 rg ⟨hs18, hs19, hs20, hs21, hs22, hs23, hs25⟩
  · intro m' c hm' hc
    rw [k4.mem, k3.mem, k2.mem, k1.mem]
    exact memw m' c hm' hc

/-- Index 25: the loop test. -/
theorem branch_step {p k S a b m : Nat} {regions : MemoryRegions}
    {vs : Reg → BitVec 64} {fl i j : Int} {r s t : Nat} {M : Nat → Nat → Int} {acc : Int}
    (cfg : NormCfg p k S a b regions vs fl i j r s t) (hmk : m ≤ k) {st : State}
    (inv : AtNorm 25 k vs M fl i j r s t acc m st) :
    ∃ f : State, GuardedRuns regions image st f 1 1 ∧
      AtNorm (if m < k then 9 else 26) k vs M fl i j r s t acc m f := by
  have hk3 := cfg.hk
  have hpow : ((2 : Int) ^ 62) = 4611686018427387904 := by norm_num
  have v12 : st.getReg .x12 = val (k : Int) := (inv.pres .x12 safe12).trans cfg.v12
  have hcmp : BitVec.slt (st.getReg .x20) (st.getReg .x12) = decide ((m : Int) < (k : Int)) := by
    rw [inv.r20, v12]
    exact slt_bridge (by rw [hpow]; omega) (by rw [hpow]; omega)
      (by rw [hpow]; omega) (by rw [hpow]; omega)
  have hfetch := fetch_of_code image st 25 (.base (.BLT .x20 .x12 (-64))) (by decide) inv.pc rfl
  by_cases hlt : m < k
  · have htrue : BitVec.slt (st.getReg .x20) (st.getReg .x12) = true := by
      rw [hcmp]; simpa using (by exact_mod_cast hlt : (m : Int) < (k : Int))
    have hstep : execInstrBr st (.BLT .x20 .x12 (-64)) = st.setPC (st.pc + signExtend13 (-64)) := by
      show (if BitVec.slt (st.getReg .x20) (st.getReg .x12) = true then _ else _) = _
      rw [if_pos htrue]
    refine ⟨execInstrBr st (.BLT .x20 .x12 (-64)), ?_, ?_⟩
    · exact GuardedRuns.ordinary hfetch rfl rfl
    · rw [if_pos hlt]
      exact
        { pc := by rw [hstep]; show st.pc + signExtend13 (-64) = _; rw [inv.pc]; rfl
          pres := by intro rg h; rw [hstep]; simpa using inv.pres rg h
          r18 := by rw [hstep]; simpa using inv.r18
          r19 := by rw [hstep]; simpa using inv.r19
          r20 := by rw [hstep]; simpa using inv.r20
          mem := by intro m' c h1 h2; rw [hstep]; simpa using inv.mem m' c h1 h2 }
  · have hfalse : ¬ (BitVec.slt (st.getReg .x20) (st.getReg .x12) = true) := by
      rw [hcmp]
      simp only [decide_eq_true_eq, not_lt]
      exact_mod_cast (by omega : k ≤ m)
    have hstep : execInstrBr st (.BLT .x20 .x12 (-64)) = st.setPC (st.pc + 4) := by
      show (if BitVec.slt (st.getReg .x20) (st.getReg .x12) = true then _ else _) = _
      rw [if_neg hfalse]
    refine ⟨execInstrBr st (.BLT .x20 .x12 (-64)), ?_, ?_⟩
    · exact GuardedRuns.ordinary hfetch rfl rfl
    · rw [if_neg hlt]
      exact
        { pc := by rw [hstep]; show st.pc + 4 = _; rw [inv.pc]; rfl
          pres := by intro rg h; rw [hstep]; simpa using inv.pres rg h
          r18 := by rw [hstep]; simpa using inv.r18
          r19 := by rw [hstep]; simpa using inv.r19
          r20 := by rw [hstep]; simpa using inv.r20
          mem := by intro m' c h1 h2; rw [hstep]; simpa using inv.mem m' c h1 h2 }

/-- The whole inner loop, from the head at row `m` to the return instruction. -/
theorem loop_run {p k S a b : Nat} {regions : MemoryRegions}
    {vs : Reg → BitVec 64} {fl i j : Int} {r s t : Nat} {M : Nat → Nat → Int}
    (cfg : NormCfg p k S a b regions vs fl i j r s t) :
    ∀ d m : Nat, m + d = k → 0 < d → ∀ st : State,
      AtNorm 9 k vs M fl i j r s t (normAcc M i j r s t m) m st →
      ∃ f : State, GuardedRuns regions image st f (d * (16 + nb fl)) (d * (19 + nb fl)) ∧
        AtNorm 26 k vs M fl i j r s t (normAcc M i j r s t k) k f := by
  intro d
  induction d with
  | zero => intro m _ h; omega
  | succ d ih =>
    intro m hmd _ st inv
    have hmk : m < k := by omega
    obtain ⟨f1, g1, inv1⟩ := body_step cfg hmk inv
    obtain ⟨f2, g2, inv2⟩ := branch_step cfg (by omega) inv1
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have hmk1 : m + 1 = k := by omega
      have : ¬ (m + 1 < k) := by omega
      rw [if_neg this] at inv2
      refine ⟨f2, ?_, ?_⟩
      · have := g1.thenDo g2
        have e1 : 15 + nb fl + 1 = 1 * (16 + nb fl) := by omega
        have e2 : 18 + nb fl + 1 = 1 * (19 + nb fl) := by omega
        rw [e1, e2] at this
        exact this
      · subst hmk1
        exact inv2
    · have hlt : m + 1 < k := by omega
      rw [if_pos hlt] at inv2
      obtain ⟨f3, g3, inv3⟩ := ih (m + 1) (by omega) hd f2 inv2
      refine ⟨f3, ?_, inv3⟩
      have hcomp := g1.thenDo (g2.thenDo g3)
      have e1 : 15 + nb fl + (1 + d * (16 + nb fl)) = (d + 1) * (16 + nb fl) := by ring
      have e2 : 18 + nb fl + (1 + d * (19 + nb fl)) = (d + 1) * (19 + nb fl) := by ring
      rw [e1, e2] at hcomp
      exact hcomp

/-- The complete subroutine: indices 6–8 set up, the loop folds `k` rows, and
index 26 returns through `x1`. -/
theorem norm_call {p k S a b : Nat} {regions : MemoryRegions}
    {vs : Reg → BitVec 64} {fl i j : Int} {r s t : Nat} {M : Nat → Nat → Int}
    (cfg : NormCfg p k S a b regions vs fl i j r s t) (ret : Nat) (st : State)
    (hpc : st.pc = word (4096 + 4 * 6))
    (hpres : ∀ rg, NormSafe rg → st.getReg rg = vs rg)
    (hmem : ∀ m' c, m' < k → c < k →
      st.getMem (word (entryAddr k m' c)) = val (M m' c))
    (hret : vs .x1 = word (4096 + 4 * ret))
    (hmask : ((word (4096 + 4 * ret) + signExtend12 0) &&& ~~~1#64 : BitVec 64)
      = word (4096 + 4 * ret)) :
    ∃ f : State, GuardedRuns regions image st f (4 + k * (16 + nb fl)) (4 + k * (19 + nb fl)) ∧
      f.pc = word (4096 + 4 * ret) ∧
      (∀ rg, NormSafe rg → f.getReg rg = vs rg) ∧
      f.getReg .x18 = val (normAcc M i j r s t k) ∧
      (∀ m' c, m' < k → c < k →
        f.getMem (word (entryAddr k m' c)) = val (normMem M fl i j r s t k m' c)) := by
  set e1 : State := execInstrBr st (.ADDI .x18 .x0 0) with he1
  set e2 : State := execInstrBr e1 (.ADD .x19 .x6 .x0) with he2
  set e3 : State := execInstrBr e2 (.ADDI .x20 .x0 0) with he3
  have c1 : WroteReg st e1 .x18 (st.getReg .x0 + signExtend12 0) := he1
  have c2 : WroteReg e1 e2 .x19 (e1.getReg .x6 + e1.getReg .x0) := he2
  have c3 : WroteReg e2 e3 .x20 (e2.getReg .x0 + signExtend12 0) := he3
  have o1 : e1.pc = word (4096 + 4 * 7) := by rw [c1.pc, hpc]; rfl
  have o2 : e2.pc = word (4096 + 4 * 8) := by rw [c2.pc, o1]; rfl
  have o3 : e3.pc = word (4096 + 4 * 9) := by rw [c3.pc, o2]; rfl
  have d18 : e3.getReg .x18 = val (normAcc M i j r s t 0) := by
    rw [c3.ne (by decide), c2.ne (by decide), c1.eq (by decide),
      show st.getReg .x0 = 0 from rfl]
    simp [normAcc]
  have d19 : e3.getReg .x19 = val ((ebase : Int) + 8 * (k : Int) * ((0 : Nat) : Int)) := by
    rw [c3.ne (by decide), c2.eq (by decide), c1.ne (by decide),
      show e1.getReg .x0 = 0 from rfl, hpres .x6 safe6, cfg.v6]
    simp only [Nat.cast_zero, mul_zero, add_zero, BitVec.add_zero]
    simp
  have d20 : e3.getReg .x20 = val ((0 : Nat) : Int) := by
    rw [c3.eq (by decide), show e2.getReg .x0 = 0 from rfl]
    simp
  have dpres : ∀ rg, NormSafe rg → e3.getReg rg = vs rg := by
    intro rg hrg
    obtain ⟨hs18, hs19, hs20, hs21, hs22, hs23, hs25⟩ := hrg
    rw [c3.ne (Ne.symm hs20), c2.ne (Ne.symm hs19), c1.ne (Ne.symm hs18)]
    exact hpres rg ⟨hs18, hs19, hs20, hs21, hs22, hs23, hs25⟩
  have dmem : ∀ m' c, m' < k → c < k →
      e3.getMem (word (entryAddr k m' c)) = val (normMem M fl i j r s t 0 m' c) := by
    intro m' c h1 h2
    rw [c3.mem, c2.mem, c1.mem, hmem m' c h1 h2, normMem_zero]
  have inv0 : AtNorm 9 k vs M fl i j r s t (normAcc M i j r s t 0) 0 e3 :=
    { pc := o3, pres := dpres, r18 := d18, r19 := d19, r20 := d20, mem := dmem }
  obtain ⟨f, gf, invf⟩ := loop_run cfg k 0 (by omega) cfg.hk0 e3 inv0
  -- index 26: return
  have x1f : f.getReg .x1 = word (4096 + 4 * ret) := (invf.pres .x1 safe1).trans hret
  have hjalr : execInstrBr f (.JALR .x0 .x1 0)
      = f.setPC ((f.getReg .x1 + signExtend12 0) &&& ~~~1#64) := rfl
  refine ⟨execInstrBr f (.JALR .x0 .x1 0), ?_, ?_, ?_, ?_, ?_⟩
  · have ge : GuardedRuns regions image st e3 3 3 := by
      have t1 : GuardedRuns regions image st e1 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image st 6 (.base (.ADDI .x18 .x0 0))
          (by decide) hpc rfl) rfl rfl
      have t2 : GuardedRuns regions image e1 e2 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image e1 7 (.base (.ADD .x19 .x6 .x0))
          (by decide) o1 rfl) rfl rfl
      have t3 : GuardedRuns regions image e2 e3 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image e2 8 (.base (.ADDI .x20 .x0 0))
          (by decide) o2 rfl) rfl rfl
      simpa using t1.thenDo (t2.thenDo t3)
    have gr : GuardedRuns regions image f (execInstrBr f (.JALR .x0 .x1 0)) 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image f 26 (.base (.JALR .x0 .x1 0))
        (by decide) invf.pc rfl) rfl rfl
    have hall := ge.thenDo (gf.thenDo gr)
    have e1' : 3 + (k * (16 + nb fl) + 1) = 4 + k * (16 + nb fl) := by omega
    have e2' : 3 + (k * (19 + nb fl) + 1) = 4 + k * (19 + nb fl) := by omega
    rw [e1', e2'] at hall
    exact hall
  · rw [hjalr, x1f]
    show ((word (4096 + 4 * ret) + signExtend12 0) &&& ~~~1#64 : BitVec 64) = _
    exact hmask
  · intro rg h; rw [hjalr]; simpa using invf.pres rg h
  · rw [hjalr]; simpa using invf.r18
  · intro m' c h1 h2; rw [hjalr]; simpa using invf.mem m' c h1 h2

end HermiteSVP.Greedy
