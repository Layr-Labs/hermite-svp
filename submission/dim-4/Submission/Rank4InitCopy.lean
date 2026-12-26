import Submission.Rank4CopyAll
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem colWrites_bound {k j n o : Nat} (hk : k≤4) (hc : j+n≤4)
    (h : o∈colWrites k j n) : o<464 := by
  have := colWrites_range hk h
  omega

/-- Official ABI to the start of sorting. Includes exact coordinates,
    zero padding, norm caches, input preservation, and precise cycle cost. -/
theorem initial_copy {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (B0 : Basis k) (hB : RiscvDimensionInput p B0) :
    ∃ t, GuardedRuns (initRegions p k) (initState (p:=p) B0) t
      (6+k*(8+8*k)) (7+k*(8+9*k)) ∧ t.pc=pcAt 22 ∧
      t.getReg .x8=workAddr (initBase p k) (40*k) ∧
      t.getReg .x9=workAddr (initBase p k) (40*k) ∧
      t.getReg .x12=BitVec.ofNat 64 k ∧ t.getReg .x15=initBase p k ∧
      t.getReg .x11=BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      (∀ j<k, workVec t (initBase p k) (40*j)=padColumn B0 j) ∧
      (∀ j<k, workWord t (initBase p k) (40*j+32)=W64 (norm4 (padColumn B0 j))) ∧
      InputIntact (p:=p) B0 t ∧
      MFrame (initState (p:=p) B0) t (initBase p k) (colWrites k 0 k) := by
  let s := initState (p:=p) B0
  let base := initBase p k
  obtain ⟨u,e0,pc0,x8,x13,x14,x9,f0,m0⟩ :=
    copy_preamble (regions:=initRegions p k) (s:=s) (base:=base)
      hk (by omega : k≤4) (by rfl) (by rfl) (by rfl) (by rfl)
  have input0 : InputIntact (p:=p) B0 s :=
    fun i j hi hj => initial_entry_mem4 hk hkp hp B0 i j hi hj
  have input1 := InputIntact.frame hk hkp hp input0 m0 (by simp)
  have ux8 : u.getReg .x8=workAddr base (40*0) := by
    rw [x8]; simp [workAddr,show signExtend12 (BitVec.ofNat 12 0)=0#64 by decide]
  obtain ⟨t,e1,pc1,t8,t14,words,norm,rf,mf⟩ :=
    copy_columns hk hkp hp B0 0 k hk (by omega) pc0 ux8 x9
      ((f0 .x12 (by decide)).trans rfl) x13 x14 input1
  have allmem : MFrame s t base (colWrites k 0 k) := by
    simpa only [List.nil_append] using m0.comp mf
  have input2 := InputIntact.frame hk hkp hp input0 allmem (fun o ho => colWrites_bound (by omega) (by omega) ho)
  have coords (j i : Nat) (hj : j<k) (hi : i<4) :
      workWord t base (40*j+8*i)=W64 (padEntry B0 i j) := by
    by_cases h : i<k
    · simpa only [Nat.zero_add] using words j hj i h
    · have hnot : 40*j+8*i ∉ colWrites k 0 k := by
        intro hm
        obtain ⟨l,hl,hm⟩ := colWrites_mem.mp hm
        simp only [Nat.zero_add] at hm
        have range := columnWrites_range (by omega : k≤4) hm
        have eq : l=j := by omega
        subst l
        rcases columnWrites_mem.mp hm with ⟨a,ha,he⟩|he <;> omega
      have zero := allmem.read (off:=40*j+8*i) (by omega)
        (fun o ho => colWrites_bound (by omega) (by omega) ho) hnot
      rw [zero,initial_zero_scratch hk hkp hp B0 (by omega)]
      simp [padEntry,h,W64]
  refine ⟨t,e0.thenDo e1,pc1,t8,(rf .x9 (by decide)).trans x9,
    (rf .x12 (by decide)).trans ((f0 .x12 (by decide)).trans rfl),
    (rf .x15 (by decide)).trans ((f0 .x15 (by decide)).trans rfl),
    (rf .x11 (by decide)).trans ((f0 .x11 (by decide)).trans rfl),?_,?_,input2,allmem⟩
  · intro j hj
    have enc : EncodedVec t base (40*j) (padColumn B0 j) := by
      unfold padColumn
      exact ⟨by simpa using coords j 0 hj (by decide),by simpa using coords j 1 hj (by decide),
        by simpa using coords j 2 hj (by decide),by simpa using coords j 3 hj (by decide)⟩
    exact enc.exact ((padColumn_cap hk hkp hp hB j).trans (by norm_num))
  · intro j hj
    simpa only [Nat.zero_add] using norm j hj

theorem initial_copy_budget {k : Nat} (hk : 0<k) (hk4 : k≤4) :
    6+k*(8+8*k)≤166 ∧ 7+k*(8+9*k)≤183 := by
  interval_cases k <;> decide

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.initial_copy
#print axioms HermiteSVP.Rank4Research.initial_copy_budget
