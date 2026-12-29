import Submission.BKZRectAfterDelete
import Submission.BKZDepFuel
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0

def RectLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (a : Nat) : Prop :=
  ∃ i < k+1, RectIterationMod lay i a

/-- All mathematical and machine data at the loop header, except for
the current PC. Covers both the expanded and one-row-deleted phases. -/
structure RectLoopInv {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (s : State)
    (B : Fin (k+1) → Fin (k+1) → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (i : Nat) : Prop where
  pad : padRows (fun (r : Fin (k+1)) (c : Fin k) => B r c.castSucc) = B
  chol : DepCholeskyInv B MU D i FP_P fpParamsBKZ.alpha
  rows : ∀ r (hr : r < k+1), rowSqQ B r hr ≤ fpParamsBKZ.S1^2
  gs : ∀ r (hr : r < k+1), gsSqQ B r hr ≤ fpParamsBKZ.M_sq_0
  regs : RectRegs lay s
  idx : rdW s (lay.sb+64) = BitVec.ofNat 64 i
  tone : getS s (lay.slot 20) FP_L_W = 1
  bmem : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r,hr⟩ (⟨c,hc⟩ : Fin k).castSucc
  dmem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a
  mumem : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b

theorem rectPhi_bound {k : Nat} (B : Fin (k+1) → Fin (k+1) → Int)
    (hk : k ≤ 32) (hgs : ∀ r (hr : r < k+1), gsSqQ B r hr ≤ fpParamsBKZ.M_sq_0) :
    (depPhi B).toNat ≤ 2^28016 := by
  have hh := depPhi_from_gso_24 B (by omega) (by simpa [fpParamsBKZ,fpParams32] using hgs)
  exact_mod_cast (show ((depPhi B).toNat : Int) ≤ (2 : Int)^28016 by rw [Int.toNat_of_nonneg (depPhi_pos B).le]; exact hh)

noncomputable def rectFuel {k : Nat} (B : Fin (k+1) → Fin (k+1) → Int) (hk : k ≤ 32)
    (hgs : ∀ r (hr : r < k+1), gsSqQ B r hr ≤ fpParamsBKZ.M_sq_0) : Nat :=
  depFuel (depPhi B).toNat (rectPhi_bound B hk hgs)

theorem rectFuel_le {k : Nat} (B : Fin (k+1) → Fin (k+1) → Int) (hk : k ≤ 32)
    (hgs : ∀ r (hr : r < k+1), gsSqQ B r hr ≤ fpParamsBKZ.M_sq_0) :
    rectFuel B hk hgs ≤ depFuelBound := depFuel_le _

theorem rectFuel_eq {k : Nat} {B C : Fin (k+1) → Fin (k+1) → Int} (hk : k ≤ 32)
    {hgsB : ∀ r (hr : r < k+1), gsSqQ B r hr ≤ fpParamsBKZ.M_sq_0}
    {hgsC : ∀ r (hr : r < k+1), gsSqQ C r hr ≤ fpParamsBKZ.M_sq_0}
    (h : depPhi C = depPhi B) : rectFuel C hk hgsC = rectFuel B hk hgsB := by
  unfold rectFuel
  congr 1
  rw [h]

theorem rectFuel_swap {k : Nat} {B C : Fin (k+1) → Fin (k+1) → Int} (hk : k ≤ 32)
    {hgsB : ∀ r (hr : r < k+1), gsSqQ B r hr ≤ fpParamsBKZ.M_sq_0}
    {hgsC : ∀ r (hr : r < k+1), gsSqQ C r hr ≤ fpParamsBKZ.M_sq_0}
    (h : 1000*depPhi C ≤ 999*depPhi B) : rectFuel C hk hgsC < rectFuel B hk hgsB := by
  apply depFuel_swap
  · have hp := depPhi_pos B; omega
  · exact_mod_cast (show (1000 : Int)*((depPhi C).toNat : Int) ≤ 999*((depPhi B).toNat : Int) by
      rw [Int.toNat_of_nonneg (depPhi_pos C).le,Int.toNat_of_nonneg (depPhi_pos B).le]; exact h)

theorem rectBudget_next {k : Nat} {B C : Fin (k+1) → Fin (k+1) → Int} (hk : k ≤ 32)
    {hgsB : ∀ r (hr : r < k+1), gsSqQ B r hr ≤ fpParamsBKZ.M_sq_0}
    {hgsC : ∀ r (hr : r < k+1), gsSqQ C r hr ≤ fpParamsBKZ.M_sq_0}
    {i j n bud : Nat} (hi1 : 1 ≤ i) (hi : i < n)
    (hb : 2*rectFuel B hk hgsB+(n-i) ≤ bud)
    (hc : (j=i+1 ∧ depPhi C = depPhi B) ∨ (j=(if i=1 then 1 else i-1) ∧ 1000*depPhi C ≤ 999*depPhi B)) :
    1 ≤ j ∧ j ≤ n ∧ 2*rectFuel C hk hgsC+(n-j) < bud := by
  rcases hc with ⟨rfl,hphi⟩ | ⟨rfl,hphi⟩
  · have hh : rectFuel C hk hgsC = rectFuel B hk hgsB := rectFuel_eq hk hphi
    omega
  · have hh : rectFuel C hk hgsC < rectFuel B hk hgsB := rectFuel_swap hk hphi
    split <;> omega

/-- Termination and all resource bounds for the cloned machine loop
after its unique zero-row deletion. -/
theorem run_rect_after_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (hk : k ≤ 32) (n : Nat) (hn : n ≤ k)
    (hlim : lay.btmpBase < 2^63)
    (hnreg : lay.ctrl3 = BitVec.ofNat 64 n) (hmreg : lay.ctrl4 = BitVec.ofNat 64 k) :
    ∀ (bud : Nat) (s : State) (B : Fin (k+1) → Fin (k+1) → Int)
      (MU : Nat → Nat → Int) (D : Nat → Int) (i : Nat),
      (hi1 : 1 ≤ i) → (hi : i ≤ n) →
      (hinv : RectLoopInv lay s B MU D i) →
      s.pc = BitVec.ofNat 64 (4096+4*1997) →
      k ≤ Module.finrank ℚ (depPrefixSpan B (k+1)) →
      gsSqQ B k (by omega) = 0 →
      2*rectFuel B hk hinv.gs+(n-i) ≤ bud →
      ∃ (sf : State) (C : Fin (k+1) → Fin (k+1) → Int) (MU' : Nat → Nat → Int) (D' : Nat → Int),
        GuardedRunsLe regions s sf (bud*cyRectIteration k+2) (bud*cyRectIteration k+2) ∧
        sf.pc = BitVec.ofNat 64 (4096+4*2333) ∧ RectLoopInv lay sf C MU' D' n ∧
        MemExcept s sf (RectLoopMod lay) ∧
        SameRowLat C B ∧ SameRowLat (cutRows C k) (cutRows B k) ∧
        (∀ t (ht : t < k+1), n ≤ t → gsSqQ C t ht = gsSqQ B t ht) ∧
        (∀ t (ht : t < k+1), n ≤ t → C ⟨t,ht⟩ = B ⟨t,ht⟩) ∧
        (∀ t, compressedPrefix C t ≤ compressedPrefix B t) ∧
        (∀ t, t ≤ k+1 → bD (gramMat C) t ≤ bD (gramMat B) t) := by
  intro bud
  induction bud using Nat.strong_induction_on with
  | ind bud ih =>
    intro s B MU D i hi1 hi inv hpc hrank hlast hbudget
    by_cases he : i=n
    · subst i
      obtain ⟨sf,rf,hpcf,hregf,hmf⟩ := run_rect_lll_guard lay (show n < 2^63 by omega) le_rfl hpc inv.regs inv.idx hnreg
      have hinvf : RectLoopInv lay sf B MU D n :=
        ⟨inv.pad,inv.chol,inv.rows,inv.gs,hregf,by rw [rdW_of_mem_eq hmf]; exact inv.idx,by rw [getS_of_mem_eq hmf]; exact inv.tone,
          fun r c hr hc => by rw [getS_of_mem_eq hmf]; exact inv.bmem r c hr hc,
          fun a ha => by rw [getS_of_mem_eq hmf]; exact inv.dmem a ha,
          fun a b ha hb => by rw [getS_of_mem_eq hmf]; exact inv.mumem a b ha hb⟩
      exact ⟨sf,B,MU,D,rf.mono (by omega) (by omega),by simpa using hpcf,hinvf,MemExcept.of_mem_eq hmf _,sameRowLat_refl _,sameRowLat_refl _,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ => le_rfl,fun _ _ => le_rfl⟩
    · have hlt : i < n := by omega
      let B0 := fun (r : Fin (k+1)) (c : Fin k) => B r c.castSucc
      have hp : padRows B0 = B := inv.pad
      have hchol : DepCholeskyInv (padRows B0) MU D i FP_P fpParamsBKZ.alpha := by rw [hp]; exact inv.chol
      have hrows : ∀ r (hr : r < k+1), rowSqQ (padRows B0) r hr ≤ fpParamsBKZ.S1^2 := by rw [hp]; exact inv.rows
      have hgs : ∀ r (hr : r < k+1), gsSqQ (padRows B0) r hr ≤ fpParamsBKZ.M_sq_0 := by rw [hp]; exact inv.gs
      obtain ⟨s1,C,MU1,D1,j,r1,hpc1,hreg1,hmem1,hlat,hinv,hrow1,hgs1,hidx,htone,hB,hD,hMU,hcut,hsuffix,hTail,hlast1,hrank1,hcase,hpref,hdetle⟩ :=
        run_rect_iteration_after_delete lay B0 MU D hi1 hlt hn hlim hchol hrows hgs
          (by rwa [hp]) (by rwa [hp]) hpc inv.regs hnreg hmreg inv.idx inv.tone inv.bmem inv.dmem inv.mumem
      rw [hp] at hlat hcut hsuffix hTail hcase hpref hdetle
      have hpad : padRows (fun (r : Fin (k+1)) (c : Fin k) => C r c.castSucc) = C :=
        padRows_of_sameRowLat B C (by intro r; rw [← hp]; simp [padRows]) hlat
      have inv1 : RectLoopInv lay s1 C MU1 D1 j := ⟨hpad,hinv,hrow1,hgs1,hreg1,hidx,htone,hB,hD,hMU⟩
      have ⟨hj1,hjn,hb⟩ := rectBudget_next hk (hgsB := inv.gs) (hgsC := hgs1) hi1 hlt hbudget hcase
      obtain ⟨sf,E,MU2,D2,r2,hpcf,invf,hmemf,hlatf,hcutf,hsuff,hTailf,hpref2,hdetle2⟩ :=
        ih (bud-1) (by omega) s1 C MU1 D1 j hj1 hjn inv1 hpc1 hrank1 hlast1 (by omega)
      have hcost : cyRectIteration k + (bud-1)*cyRectIteration k+2 = bud*cyRectIteration k+2 := by
        have he : bud = 1+(bud-1) := by omega
        conv_rhs => rw [he,Nat.add_mul,one_mul]
      exact ⟨sf,E,MU2,D2,(r1.thenDo r2).mono (by omega) (by omega),hpcf,invf,
        (hmem1.mono fun a h => ⟨i,by omega,h⟩).trans hmemf,
        sameRowLat_trans hlatf hlat,sameRowLat_trans hcutf hcut,
        fun t ht hnt => (hsuff t ht hnt).trans (hsuffix t ht hnt),
        fun t ht hnt => (hTailf t ht hnt).trans (hTail t ht hnt),fun t => (hpref2 t).trans (hpref t),fun t ht => (hdetle2 t ht).trans (hdetle t ht)⟩

#print axioms run_rect_after_loop
end HermiteSVP.Gen
