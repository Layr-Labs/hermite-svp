import Submission.Rank4DotPhase

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- At PC 437 the preceding Gram-cache instructions have saved the
    six scalar entries used by the rank-three projected-coordinate formula. -/
def GramCache (s : State) (base : Word) : Prop :=
  workWord s base 176 = s.getReg .x20 ∧ workWord s base 192 = s.getReg .x22 ∧
  workWord s base 200 = s.getReg .x23 ∧ workWord s base 208 = s.getReg .x24 ∧
  workWord s base 216 = s.getReg .x25 ∧ workWord s base 224 = s.getReg .x26

def gramDen (s : State) : BitVec 128 :=
  C0 s * reg128 s .x20 + C1 s * reg128 s .x22 + C2 s * reg128 s .x23

def gramNum (s : State) : BitVec 128 :=
  C0 s * reg128 s .x26 + C1 s * reg128 s .x24 + C2 s * reg128 s .x25

def denWord (s : State) : BitVec 128 := wideWord (s.getReg .x30) (s.getReg .x29)

/-- The 104-instruction cofactor preparation block performs all Gram
    determinant and numerator arithmetic exactly modulo 2^128, including
    loads/stores; its only writes are the three cofactors and denominator.
    Preconditions are the cached Gram entries and the ABI scratch invariant. -/
theorem cofactor_prepare {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 437) (hb : s.getReg .x15 = base)
    (safe : ScratchSafe regions base) (cache : GramCache s base) :
    ∃ t, GuardedRuns regions s t 104 134 ∧ t.pc = pcAt 541 ∧
      accWord t = gramNum s ∧ denWord t = gramDen s ∧
      (∀ r : Reg, r ∉ macClobber → t.getReg r = s.getReg r) ∧
      (∀ a, a ∉ ([workAddr base 240,workAddr base 248,workAddr base 256,workAddr base 264,
        workAddr base 272,workAddr base 280,workAddr base 304,workAddr base 312] : List Word) →
        t.getMem a = s.getMem a) := by
  obtain ⟨u,r0,p0,c0,c1,c2,f0,m0⟩ := cofactors_prepare (regions := regions) hpc hb safe
  have bu := (f0 .x15 (by decide)).trans hb
  obtain ⟨v,r1,p1,accD,f1,m1⟩ := dot_den (regions := regions) p0 bu safe
  have bv := (f1 .x15 (by decide)).trans bu
  obtain ⟨w,r2,p2,dout,f2,m2⟩ := save_pair (regions := regions) (idx := 502) (off := 304)
    (by decide) p1 bv safe (by decide) (by decide) rfl rfl
  have bw := (f2 .x15).trans bv
  obtain ⟨z,r3,p3,accN,f3,m3⟩ := dot_num (regions := regions) p2 bw safe
  have bz := (f3 .x15 (by decide)).trans bw
  obtain ⟨t,r4,p4,dl,dh,f4,m4⟩ := load_pair (regions := regions) (idx := 539) (off := 304)
    (by decide) p3 bz safe (by decide) (by decide) rfl rfl
  have hu (off : Nat) (h : off < 240) : workWord u base off = workWord s base off := by
    unfold workWord
    apply m0
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or]
    exact ⟨workAddr_distinct base (by omega) (by decide) (by omega),
      workAddr_distinct base (by omega) (by decide) (by omega),
      workAddr_distinct base (by omega) (by decide) (by omega),
      workAddr_distinct base (by omega) (by decide) (by omega),
      workAddr_distinct base (by omega) (by decide) (by omega),
      workAddr_distinct base (by omega) (by decide) (by omega)⟩
  have hw (off : Nat) (h : off < 240) : workWord w base off = workWord s base off := by
    unfold workWord
    rw [m2 _ (workAddr_distinct base (by omega) (by decide) (by omega))
        (workAddr_distinct base (by omega) (by decide) (by omega)),m1]
    exact hu off h
  have h_D : accWord v = gramDen s := by
    rw [accD]; unfold dotCofactors gramDen
    rw [c0,c1,c2,hu 176 (by decide),hu 192 (by decide),hu 200 (by decide)]
    rw [cache.1,cache.2.1,cache.2.2.1]
  have hw0 : workWide w base 240 = C0 s := by
    rw [workWide_frame m2 (off := 240) (by decide) (by decide) (by decide) (by decide)]
    unfold workWide workWord; rw [m1,m1]; exact c0
  have hw1 : workWide w base 256 = C1 s := by
    rw [workWide_frame m2 (off := 256) (by decide) (by decide) (by decide) (by decide)]
    unfold workWide workWord; rw [m1,m1]; exact c1
  have hw2 : workWide w base 272 = C2 s := by
    rw [workWide_frame m2 (off := 272) (by decide) (by decide) (by decide) (by decide)]
    unfold workWide workWord; rw [m1,m1]; exact c2
  have h_N : accWord z = gramNum s := by
    rw [accN]; unfold dotCofactors gramNum
    rw [hw0,hw1,hw2,hw 224 (by decide),hw 208 (by decide),hw 216 (by decide)]
    rw [cache.2.2.2.2.2,cache.2.2.2.1,cache.2.2.2.2.1]
  refine ⟨t,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4,p4,?_,?_,?_,?_⟩
  · unfold accWord
    rw [f4 .x28 (by decide) (by decide),f4 .x27 (by decide) (by decide)]
    exact h_N
  · unfold denWord
    rw [dl,dh]
    change workWide z base 304 = gramDen s
    unfold workWide workWord
    rw [m3,m3]
    change workWide w base 304 = gramDen s
    rw [dout,h_D]
  · intro r hr
    have hr' : r ∉ ([.x27,.x28,.x29,.x30,.x31] : List Reg) := by
      simp [macClobber] at hr ⊢; tauto
    have h29 : r ≠ .x29 := by intro h; apply hr; simp [macClobber,h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [macClobber,h]
    rw [f4 r h29 h30,f3 r hr,f2 r,f1 r hr,f0 r hr']
  · intro a ha
    have h304 : a ≠ workAddr base 304 := by intro h; apply ha; simp [h]
    have h312 : a ≠ workAddr base 312 := by intro h; apply ha; simp [h]
    have hh : a ∉ ([workAddr base 240,workAddr base 248,workAddr base 256,workAddr base 264,
        workAddr base 272,workAddr base 280] : List Word) := by simp at ha ⊢; tauto
    rw [m4,m3,m2 a h304 h312,m1,m0 a hh]

end HermiteSVP.Rank4Research
