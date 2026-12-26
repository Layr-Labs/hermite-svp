import Submission.Rank4CofactorContracts

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def workAddr (base : Word) (off : Nat) : Word :=
  base + signExtend12 (BitVec.ofNat 12 off)

def workWord (s : State) (base : Word) (off : Nat) : Word := s.getMem (workAddr base off)

def workWide (s : State) (base : Word) (off : Nat) : BitVec 128 :=
  wideWord (workWord s base (off+8)) (workWord s base off)

/-- Every 8-byte aligned word in the exact reserved 464-byte workspace is
    accessible and both readable and writable. -/
def ScratchSafe (regions : MemoryRegions) (base : Word) : Prop :=
  ∀ i : Fin 58, let addr := workAddr base (8*i.val)
    accessValid addr 8 = true ∧
    regions.permits image addr.toNat 8 false = true ∧
    regions.permits image addr.toNat 8 true = true

theorem scratch_permits {regions : MemoryRegions} {base : Word} (h : ScratchSafe regions base)
    {off : Nat} (hlo : off % 8 = 0) (hhi : off < 464) :
    accessValid (workAddr base off) 8 = true ∧
    regions.permits image (workAddr base off).toNat 8 false = true ∧
    regions.permits image (workAddr base off).toNat 8 true = true := by
  have hh := h ⟨off/8, by omega⟩
  have he : 8*(off/8) = off := by omega
  simpa only [he] using hh

theorem workAddr_ne (base : Word) {a b : Nat}
    (hne : signExtend12 (BitVec.ofNat 12 a) ≠ signExtend12 (BitVec.ofNat 12 b)) :
    workAddr base a ≠ workAddr base b := by
  unfold workAddr
  exact fun h => hne ((BitVec.add_right_inj base).mp h)

theorem workAddr_distinct (base : Word) {a b : Nat} (ha : a<464) (hb : b<464) (hne : a≠b) :
    workAddr base a ≠ workAddr base b := by
  apply workAddr_ne
  intro h
  have h' := congrArg (fun x : Word => x.truncate 12) h
  have hh (n : Nat) (hn : n<464) : (signExtend12 (BitVec.ofNat 12 n)).truncate 12 =
      BitVec.ofNat 12 n := by
    apply BitVec.eq_of_toNat_eq
    unfold signExtend12
    simp only [BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_ofNat]
    split <;> omega
  rw [hh a ha,hh b hb] at h'
  have hn := congrArg BitVec.toNat h'
  simp only [BitVec.toNat_ofNat] at hn
  exact hne (by omega)

theorem step_work_ld {regions : MemoryRegions} {s : State} {base : Word} {idx off : Nat} {rd : Reg}
    (hidx : idx<755) (hpc : s.pc = pcAt idx) (hbase : s.getReg .x15 = base)
    (hs : ScratchSafe regions base) (hal : off % 8=0) (hhi : off<464)
    (hexp : expectedInstr idx = some (.base (.LD rd .x15 (BitVec.ofNat 12 off)))) :
    GuardedRuns regions s ((s.setReg rd (workWord s base off)).setPC (pcAt (idx+1))) 1 1 := by
  obtain ⟨hacc,hread,_⟩ := scratch_permits hs hal hhi
  exact step_ld hidx hpc hexp (addr := workAddr base off) (by unfold workAddr; rw [hbase]) hread hacc

theorem step_work_sd {regions : MemoryRegions} {s : State} {base : Word} {idx off : Nat} {rs : Reg}
    (hidx : idx<755) (hpc : s.pc = pcAt idx) (hbase : s.getReg .x15 = base)
    (hs : ScratchSafe regions base) (hal : off % 8=0) (hhi : off<464)
    (hexp : expectedInstr idx = some (.base (.SD .x15 rs (BitVec.ofNat 12 off)))) :
    GuardedRuns regions s ((s.setMem (workAddr base off) (s.getReg rs)).setPC (pcAt (idx+1))) 1 1 := by
  obtain ⟨hacc,_,hwrite⟩ := scratch_permits hs hal hhi
  exact step_sd hidx hpc hexp (addr := workAddr base off) (by unfold workAddr; rw [hbase]) hwrite hacc

theorem mem_write_spec {s : State} {addr v p : Word} :
    let t := (s.setMem addr v).setPC p
    t.pc = p ∧ (∀ r : Reg, t.getReg r = s.getReg r) ∧
      t.getMem addr = v ∧ (∀ a, a ≠ addr → t.getMem a = s.getMem a) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro r; rfl
  · simp
  · intro a ha; simp [ha]


end HermiteSVP.Rank4Research
