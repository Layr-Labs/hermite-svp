import Submission.BKZRectLoop
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0

def RectAfterLayout {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (n : Nat) : RectLayout regions k inL outL :=
  {lay with ctrl3 := BitVec.ofNat 64 (n-1), ctrl4 := BitVec.ofNat 64 k}

def cyRectBefore (k bud : Nat) : Nat := (bud+2*depFuelBound+k)*cyRectIteration k+2

/-- Starting with exactly one dependent row within the active prefix, the
actual loop must delete a zero row and finish with the prefix reduced.
The active rows, not just the physical array, generate the input lattice. -/
theorem run_rect_before_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (hk : k ≤ 24) (n : Nat) (hn : n ≤ k+1)
    (hlim : lay.btmpBase < 2^63)
    (hnreg : lay.ctrl3 = BitVec.ofNat 64 n) (hmreg : lay.ctrl4 = BitVec.ofNat 64 (k+1)) :
    ∀ (bud : Nat) (s : State) (B : Fin (k+1) → Fin (k+1) → Int)
      (MU : Nat → Nat → Int) (D : Nat → Int) (i : Nat),
      (hi1 : 1 ≤ i) → (hi : i ≤ n) →
      (hinv : RectLoopInv lay s B MU D i) →
      s.pc = BitVec.ofNat 64 (4096+4*1997) →
      k ≤ Module.finrank ℚ (depPrefixSpan B (k+1)) →
      bD (gramMat B) n = 0 →
      2*rectFuel B hk hinv.gs+(n-i) ≤ bud →
      ∃ (sf : State) (C : Fin (k+1) → Fin (k+1) → Int) (MU' : Nat → Nat → Int) (D' : Nat → Int),
        GuardedRunsLe regions s sf (cyRectBefore k bud) (cyRectBefore k bud) ∧
        sf.pc = BitVec.ofNat 64 (4096+4*2333) ∧ RectLoopInv (RectAfterLayout lay n) sf C MU' D' (n-1) ∧
        MemExcept s sf (RectLoopMod lay) ∧
        SameRowLat C B ∧ SameRowLat (cutRows C k) B ∧
        (∀ t (ht : t < k), n-1 ≤ t → gsSqQ C t (by omega) = gsSqQ B (t+1) (by omega)) ∧
        (∀ t (ht : t < k), n-1 ≤ t → C ⟨t,by omega⟩ = B ⟨t+1,by omega⟩) ∧
        (∀ t, compressedPrefix C t ≤ compressedPrefix B t) ∧
        (∀ t, t ≤ k → bD (gramMat B) (t+1) = 0 →
          ∃ A : Fin (k+1) → Fin (k+1) → Int,
            SameRowLat (cutRows A t) (cutRows B (t+1)) ∧ bD (gramMat C) t ≤ bD (gramMat A) t) := by
  intro bud
  induction bud using Nat.strong_induction_on with
  | ind bud ih =>
    intro s B MU D i hi1 hi inv hpc hrank hzero hbudget
    have hlt : i < n := by
      by_contra he
      have hh := dep_bD_pos B hn (by intro l hl; exact inv.chol.hpos l (by omega))
      omega
    let B0 := fun (r : Fin (k+1)) (c : Fin k) => B r c.castSucc
    have hp : padRows B0 = B := inv.pad
    have hchol : DepCholeskyInv (padRows B0) MU D i FP_P fpParamsBKZ.alpha := by rw [hp]; exact inv.chol
    have hrows : ∀ r (hr : r < k+1), rowSqQ (padRows B0) r hr ≤ fpParamsBKZ.S1^2 := by rw [hp]; exact inv.rows
    have hgs : ∀ r (hr : r < k+1), gsSqQ (padRows B0) r hr ≤ fpParamsBKZ.M_sq_0 := by rw [hp]; exact inv.gs
    obtain ⟨s1,C,MU1,D1,j,deleted,r1,hpc1,hreg1,hmem1,hlat,hinv,hrow1,hgs1,hidx,htone,hB,hD,hMU,hcase,hpref,hext⟩ :=
      run_rect_iteration_before_delete lay B0 MU D hi1 hlt hn hlim hchol hrows hgs hpc inv.regs hnreg hmreg inv.idx inv.tone inv.bmem inv.dmem inv.mumem
    rw [hp] at hlat hcase hpref hext
    have hpad : padRows (fun (r : Fin (k+1)) (c : Fin k) => C r c.castSucc) = C :=
      padRows_of_sameRowLat B C (by intro r; rw [← hp]; simp [padRows]) hlat
    have hrank1 : k ≤ Module.finrank ℚ (depPrefixSpan C (k+1)) := by rw [dep_full_span_eq hlat]; exact hrank
    have hmem1' : MemExcept s s1 (RectLoopMod lay) := hmem1.mono fun a h => ⟨i,by omega,h⟩
    cases deleted
    · simp only [Bool.false_eq_true,if_false] at hreg1 hcase
      obtain ⟨hzero1,hsuffix,hTail,hcase⟩ := hcase
      have inv1 : RectLoopInv lay s1 C MU1 D1 j := ⟨hpad,hinv,hrow1,hgs1,hreg1,hidx,htone,hB,hD,hMU⟩
      have ⟨hj1,hjn,hb⟩ := rectBudget_next hk (hgsB := inv.gs) (hgsC := hgs1) hi1 hlt hbudget hcase
      obtain ⟨sf,E,MU2,D2,r2,hpcf,invf,hmemf,hlatf,hcutf,hsuff,hTailf,hpref2,hext2⟩ :=
        ih (bud-1) (by omega) s1 C MU1 D1 j hj1 hjn inv1 hpc1 hrank1 (hzero1.trans hzero) (by omega)
      have hcost : cyRectIteration k + cyRectBefore k (bud-1) ≤ cyRectBefore k bud := by
        unfold cyRectBefore
        have hh : bud+2*depFuelBound+k=1+((bud-1)+2*depFuelBound+k) := by omega
        conv_rhs => rw [hh,Nat.add_mul,one_mul]
        omega
      refine ⟨sf,E,MU2,D2,(r1.thenDo r2).mono (by omega) (by omega),hpcf,invf,hmem1'.trans hmemf,
         sameRowLat_trans hlatf hlat,sameRowLat_trans hcutf hlat,
         fun t ht hnt => (hsuff t ht hnt).trans (hsuffix (t+1) (by omega) (by omega)),
         fun t ht hnt => (hTailf t ht hnt).trans (hTail (t+1) (by omega) (by omega)),fun t => (hpref2 t).trans (hpref t),?_⟩
      intro t ht hz
      obtain ⟨hlat',hz'⟩ := hext t ht hz
      obtain ⟨A,hA,hA'⟩ := hext2 t ht hz'
      exact ⟨A,sameRowLat_trans hA hlat',hA'⟩
    · simp only [if_true] at hreg1 hcase
      obtain ⟨hj,hlast,hcut,hsuffix,hTail⟩ := hcase
      subst j
      let lay' := RectAfterLayout lay n
      have inv1 : RectLoopInv lay' s1 C MU1 D1 i := ⟨hpad,hinv,hrow1,hgs1,hreg1,hidx,htone,hB,hD,hMU⟩
      have hfuel := rectFuel_le C hk hgs1
      obtain ⟨sf,E,MU2,D2,r2,hpcf,invf,hmemf,hlatf,hcutf,hsuff,hTailf,hpref2,hdetle2⟩ :=
        run_rect_after_loop lay' hk (n-1) (by omega) hlim rfl rfl (2*depFuelBound+k) s1 C MU1 D1 i hi1 (by omega) inv1 hpc1 hrank1 hlast (by omega)
      have hcost : cyRectIteration k + ((2*depFuelBound+k)*cyRectIteration k+2) ≤ cyRectBefore k bud := by
        unfold cyRectBefore
        have hh : (1+(2*depFuelBound+k))*cyRectIteration k ≤ (bud+2*depFuelBound+k)*cyRectIteration k := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,one_mul] at hh
        omega
      refine ⟨sf,E,MU2,D2,(r1.thenDo r2).mono (by omega) (by omega),hpcf,invf,hmem1'.trans hmemf,
         sameRowLat_trans hlatf hlat,sameRowLat_trans hcutf hcut,
         fun t ht hnt => (hsuff t (by omega) hnt).trans (hsuffix t ht hnt),
         fun t ht hnt => (hTailf t (by omega) hnt).trans (hTail t ht hnt),fun t => (hpref2 t).trans (hpref t),?_⟩
      intro t ht hz
      exact ⟨C,hext t ht hz,hdetle2 t (by omega)⟩

#print axioms run_rect_before_loop
end HermiteSVP.Gen
