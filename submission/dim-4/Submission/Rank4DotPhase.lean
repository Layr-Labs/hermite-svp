import Submission.Rank4CofactorPhase

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev macClobber : List Reg := [.x6,.x7,.x10,.x27,.x28,.x29,.x30,.x31]

def dotCofactors (s : State) (base : Word) (x y z : Nat) : BitVec 128 :=
  workWide s base 240 * (workWord s base x).signExtend 128 +
  workWide s base 256 * (workWord s base y).signExtend 128 +
  workWide s base 272 * (workWord s base z).signExtend 128

/-- Entire den cofactor dot product. -/
theorem dot_den {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 467) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 35 44 ∧ t.pc = pcAt 502 ∧
      accWord t = dotCofactors s base 176 192 200 ∧
      (∀ r : Reg, r ∉ macClobber → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨v0,r0,p0,a0,f0,m0⟩ := zero_acc (regions := regions) (idx := 467)
    (by decide) hpc rfl rfl
  have b0 : v0.getReg .x15 = base := (f0 .x15 (by decide) (by decide)).trans hb
  obtain ⟨v1,r1,p1,a1,f1,m1⟩ :=
    load_mac (regions := regions) (idx := 469) (off := 240) (scalar := 176)
      (by decide) p0 b0 safe (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl (fun h => cofmac_mod_472 h)
  have b1 : v1.getReg .x15 = base := (f1 .x15 (by decide)).trans b0
  obtain ⟨v2,r2,p2,a2,f2,m2⟩ :=
    load_mac (regions := regions) (idx := 480) (off := 256) (scalar := 192)
      (by decide) p1 b1 safe (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl (fun h => cofmac_mod_483 h)
  have b2 : v2.getReg .x15 = base := (f2 .x15 (by decide)).trans b1
  obtain ⟨v3,r3,p3,a3,f3,m3⟩ :=
    load_mac (regions := regions) (idx := 491) (off := 272) (scalar := 200)
      (by decide) p2 b2 safe (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl (fun h => cofmac_mod_494 h)
  refine ⟨v3,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3,p3,?_,?_,?_⟩
  · have hm1 : ∀ a, v1.getMem a = s.getMem a := fun a => (m1 a).trans (m0 a)
    have hm2 : ∀ a, v2.getMem a = s.getMem a := fun a => (m2 a).trans (hm1 a)
    rw [a3,a2,a1,a0]
    unfold dotCofactors workWide workWord
    rw [hm2,hm2,hm2,hm1,hm1,hm1,m0,m0,m0,BitVec.zero_add]
  · intro r hr
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [macClobber,h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [macClobber,h]
    exact (f3 r hr).trans ((f2 r hr).trans ((f1 r hr).trans (f0 r h27 h28)))
  · intro a; rw [m3,m2,m1,m0]

/-- Entire num cofactor dot product. -/
theorem dot_num {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 504) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 35 44 ∧ t.pc = pcAt 539 ∧
      accWord t = dotCofactors s base 224 208 216 ∧
      (∀ r : Reg, r ∉ macClobber → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨v0,r0,p0,a0,f0,m0⟩ := zero_acc (regions := regions) (idx := 504)
    (by decide) hpc rfl rfl
  have b0 : v0.getReg .x15 = base := (f0 .x15 (by decide) (by decide)).trans hb
  obtain ⟨v1,r1,p1,a1,f1,m1⟩ :=
    load_mac (regions := regions) (idx := 506) (off := 240) (scalar := 224)
      (by decide) p0 b0 safe (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl (fun h => cofmac_mod_509 h)
  have b1 : v1.getReg .x15 = base := (f1 .x15 (by decide)).trans b0
  obtain ⟨v2,r2,p2,a2,f2,m2⟩ :=
    load_mac (regions := regions) (idx := 517) (off := 256) (scalar := 208)
      (by decide) p1 b1 safe (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl (fun h => cofmac_mod_520 h)
  have b2 : v2.getReg .x15 = base := (f2 .x15 (by decide)).trans b1
  obtain ⟨v3,r3,p3,a3,f3,m3⟩ :=
    load_mac (regions := regions) (idx := 528) (off := 272) (scalar := 216)
      (by decide) p2 b2 safe (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl (fun h => cofmac_mod_531 h)
  refine ⟨v3,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3,p3,?_,?_,?_⟩
  · have hm1 : ∀ a, v1.getMem a = s.getMem a := fun a => (m1 a).trans (m0 a)
    have hm2 : ∀ a, v2.getMem a = s.getMem a := fun a => (m2 a).trans (hm1 a)
    rw [a3,a2,a1,a0]
    unfold dotCofactors workWide workWord
    rw [hm2,hm2,hm2,hm1,hm1,hm1,m0,m0,m0,BitVec.zero_add]
  · intro r hr
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [macClobber,h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [macClobber,h]
    exact (f3 r hr).trans ((f2 r hr).trans ((f1 r hr).trans (f0 r h27 h28)))
  · intro a; rw [m3,m2,m1,m0]

end HermiteSVP.Rank4Research
