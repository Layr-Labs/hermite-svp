import Submission.Rank4HistoryBound
import Submission.Rank4FinalOutput4
import Submission.Rank4FinalHermiteQuality
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- Certified refined worst-case budget, using separate monotone prefix
    potentials for the rank-one and rank-two contraction counts. -/
def WFinal : Nat := 912761

theorem rank4_run_k1_tight {p : Nat} (hp1 : 1≤p) (hp4 : p≤4) (basis : Basis 1)
    (hB : RiscvDimensionInput p basis) :
    let result := execute image WFinal (initState (p:=p) basis) (some (initRegions p 1))
    result.exit=.success ∧
      HermiteShortVector sharpA sharpB basis (riscvDimensionOutput p 1 A B result.state) ∧
      result.cycles≤41 := by
  dsimp only
  obtain ⟨s,c,hc,run,pc,h9,h12,h15,h11,⟨v,records,perm,_,_⟩,_,_⟩ :=
    initial_sorted (k:=1) (p:=p) (by decide) hp1 hp4 basis hB
  have hc2 : c≤2 := by simpa [sortBudget] using hc
  obtain ⟨e,he⟩ := perm
  have e0 : e 0=0 := Subsingleton.elim _ _
  have hv : v 0=padColumn basis 0 := by
    simpa [e0] using he 0
  have hs : workVec s (initBase p 1) 0=padColumn basis 0 := by
    have h := (records 0 (by decide)).1
    simpa [hv] using h
  obtain ⟨u,run',pc',_,_,rf,mem⟩ :=
    sorted_dispatch (k:=1) (p:=p) (by decide) hp1 hp4 pc h15 h9
  have hpc' : u.pc=pcAt 116 := by simpa using pc'
  have hu : workVec u (initBase p 1) 0=padColumn basis 0 := by
    unfold workVec workWord at hs ⊢
    simpa only [mem] using hs
  have hu11 : u.getReg .x11=outputBase p 1 := (rf .x11 (by decide)).trans h11
  have hu12 : u.getReg .x12=BitVec.ofNat 64 1 := (rf .x12 (by decide)).trans h12
  have hu15 : u.getReg .x15=initBase p 1 := (rf .x15 (by decide)).trans h15
  have runAll : GuardedRuns (initRegions p 1) (initState (p:=p) basis) u (25+c) (27+c) := by
    convert run.thenDo run' using 1 <;> omega
  have fuelEq : 25+c+(6+6*1)+(WFinal-(25+c+(6+6*1)))=WFinal := by
    unfold WFinal; omega
  obtain ⟨t,halt,hout⟩ := output_halt (p:=p) (k:=1) (by decide) hp1 hp4
    runAll hpc' hu15 hu11 hu12 (WFinal-(25+c+(6+6*1)))
  rw [fuelEq] at halt
  rw [halt]
  have hval : riscvDimensionOutput p 1 A B t=fun _ => basis 0 0 := by
    rw [hout,hu]
    funext i
    fin_cases i
    simp [outputProjection,officialVec,padColumn,padEntry]
  refine ⟨rfl,?_,by dsimp; omega⟩
  rw [hval]
  exact rank4_column_k1_short hB.1

/-- Complete certified execution for every supported actual dimension and
    input precision. This is unconditional under the official input ABI. -/
theorem run_certified {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (basis : Basis k) (hB : RiscvDimensionInput p basis) :
    let result := execute image WFinal (riscvDimensionInitial p image basis S A B) (some (dimensionRegions p k image S A B))
    result.exit=.success ∧ HermiteShortVector sharpA sharpB basis (riscvDimensionOutput p k A B result.state) ∧ result.cycles≤WFinal := by
  by_cases hk1 : k=1
  · subst k
    obtain ⟨exit,short,cy⟩ := rank4_run_k1_tight (by omega) hp basis hB
    exact ⟨exit,short,cy.trans (by decide)⟩
  · have hk2 : 1<k := by omega
    have hk4 : k≤4 := by omega
    obtain ⟨s,v,sp,cy,hs,hc,run,ready⟩ := reduction_initial hk2 hkp hp basis hB
    obtain ⟨t,w,z,q,rs,st,ct,hist,hq,hqk,hst,hct,run',core,term⟩ := reduction_finish hkp hp hB.1 ready
    have hcost := hist.cost_bound_refined hk hk4 (ready.toReductionCore.positive hB.1) (fun i hi => (ready.records i hi).2.2)
    have hb := endCost_bound hk4 hq hqk
    have hsp : sp+st≤449+897882+1687 := by omega
    have hcy : cy+ct≤449+897882+1687 := by omega
    have pre := run.thenDo run'
    by_cases h4 : k=4
    · subst k
      have hp4 : p=4 := by omega
      subst p
      obtain ⟨u,nstep,ncyc,hnstep,hncyc,ex,short⟩ := rank4_final_output hB.1 pre core term
      have hbudget : sp+st+nstep+(WFinal-(sp+st+nstep))=WFinal := by unfold WFinal; omega
      have done := ex (WFinal-(sp+st+nstep))
      rw [hbudget] at done
      change execute image WFinal (riscvDimensionInitial 4 image basis S A B) (some (dimensionRegions 4 4 image S A B)) = _ at done
      dsimp only
      rw [done]
      exact ⟨rfl,short,by dsimp; unfold WFinal; omega⟩
    · have hpc : t.pc=pcAt 116 := by
        rcases term with ⟨pc,_⟩ | ⟨pc,_⟩ | ⟨_,hk4',_⟩
        · exact pc
        · exact pc
        · contradiction
      have hsmall : 6+6*k≤30 := by omega
      have hh : sp+st+(6+6*k)+(WFinal-(sp+st+(6+6*k)))=WFinal := by unfold WFinal; omega
      obtain ⟨u,ex,short⟩ := terminal_direct_halt hk hkp hp hB.1 pre core term hpc (WFinal-(sp+st+(6+6*k)))
      rw [hh] at ex
      change execute image WFinal (riscvDimensionInitial p image basis S A B) (some (dimensionRegions p k image S A B)) = _ at ex
      dsimp only
      rw [ex]
      exact ⟨rfl,short,by dsimp; unfold WFinal; omega⟩

/-- Final unconditional prefix certificate of the exact 755-word image. -/
theorem final_certificate : RiscvPrefixCertificate n image WFinal S sharpA sharpB := by
  refine ⟨by unfold SupportedDimension n; decide,by decide,by decide,by decide,?_⟩
  intro p k hk hkp hp
  exact ⟨layout hk hkp hp, riscvDimensionSolvesWithin_of_deterministic (run_certified hk hkp hp)⟩

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.run_certified
#print axioms HermiteSVP.Rank4Research.final_certificate
