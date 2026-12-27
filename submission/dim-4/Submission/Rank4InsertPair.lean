import Submission.Rank4DispatchGram
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
/-- Instructions 105–107 compute the left pointer and load both cached norms. -/
theorem insert_pair_load {regions : MemoryRegions} {s : State} {base : Word} {j : Nat}
    (hj : j<3) (pc : s.pc=pcAt 105)
    (h8 : s.getReg .x8=workAddr base (40*(j+1))) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 3 3 ∧ t.pc=pcAt 108 ∧
      t.getReg .x6=workAddr base (40*j) ∧ t.getReg .x30=workWord s base (40*(j+1)+32) ∧
      t.getReg .x31=workWord s base (40*j+32) ∧ RFrame s t pairClobber ∧
      (∀ a, t.getMem a=s.getMem a) := by
  let l := 40*j
  let r := 40*(j+1)
  let s1 := (s.setReg .x6 (workAddr base l)).setPC (pcAt 106)
  have e1 : GuardedRuns regions s s1 1 1 := by
    have e := step_addi (regions:=regions) (idx:=105) (rd:=.x6) (rs1:=.x8) (imm:=(-40)) (by decide) pc rfl h8
    rwa [workAddr_prev base j (by omega)] at e
  obtain ⟨_,v1,f1,m1⟩ := reg_write_spec (s:=s) (rd:=.x6) (v:=workAddr base l) (p:=pcAt 106) (by decide)
  obtain ⟨ar,pr,_⟩ := scratch_permits safe (off:=40*(j+1)+32) (by omega) (by omega)
  obtain ⟨al,pl,_⟩ := scratch_permits safe (off:=40*j+32) (by omega) (by omega)
  let s2 := (s1.setReg .x30 (s1.getMem (workAddr base (r+32)))).setPC (pcAt 107)
  have e2 : GuardedRuns regions s1 s2 1 1 :=
    step_ld (idx:=106) (rd:=.x30) (rs1:=.x8) (off:=32) (by decide) rfl rfl (by rw [f1 .x8 (by decide),h8]; exact workAddr_shift base r 32 (by dsimp [r]; omega)) pr ar
  obtain ⟨_,v2,f2,m2⟩ := reg_write_spec (s:=s1) (rd:=.x30) (v:=s1.getMem (workAddr base (r+32))) (p:=pcAt 107) (by decide)
  let t := (s2.setReg .x31 (s2.getMem (workAddr base (l+32)))).setPC (pcAt 108)
  have e3 : GuardedRuns regions s2 t 1 1 :=
    step_ld (idx:=107) (rd:=.x31) (rs1:=.x6) (off:=32) (by decide) rfl rfl (by rw [f2 .x6 (by decide),v1]; exact workAddr_shift base l 32 (by dsimp [l]; omega)) pl al
  obtain ⟨_,v3,f3,m3⟩ := reg_write_spec (s:=s2) (rd:=.x31) (v:=s2.getMem (workAddr base (l+32))) (p:=pcAt 108) (by decide)
  refine ⟨t,e1.thenDo e2 |>.thenDo e3,rfl,?_,?_,?_,?_,?_⟩
  · rw [f3 .x6 (by decide),f2 .x6 (by decide),v1]
  · rw [f3 .x30 (by decide),v2,m1]; rfl
  · rw [v3,m2,m1]; rfl
  · intro reg h
    simp only [pairClobber,List.mem_cons,List.mem_nil_iff,or_false,not_or] at h
    rw [f3 reg h.2.2.1,f2 reg h.2.1,f1 reg h.1]
  · intro a; rw [m3,m2,m1]

/-- Compare and conditionally exchange the actual two adjacent records,
    returning to PC 110 after a swap, or PC 113. The cost is four cycles without a swap, 24 with one. -/
theorem insert_pair_compare {regions : MemoryRegions} {s : State} {base : Word} {k j : Nat}
    (hk : k≤4) (hj : j+1<k) (pc : s.pc=pcAt 105)
    (h8 : s.getReg .x8=workAddr base (40*(j+1))) (safe : ScratchSafe regions base)
    {v : Columns4} (rec : RecordMatches s base k v) :
    ∃ t, ∃ c : Nat, c=(if norm4 (v (j+1))<norm4 (v j) then 24 else 4) ∧ GuardedRuns regions s t c c ∧ t.pc=(if norm4 (v (j+1))<norm4 (v j) then pcAt 110 else pcAt 113) ∧
      t.getReg .x6=workAddr base (40*j) ∧ RFrame s t pairClobber ∧ MFrame s t base (sortWrites k) ∧
      RecordMatches t base k (compareColumns v j) := by
  obtain ⟨u,e0,pc0,x6,x30,x31,f0,m0⟩ := insert_pair_load (by omega : j<3) pc h8 safe
  have cmp : BitVec.slt (u.getReg .x30) (u.getReg .x31)=decide (norm4 (v (j+1))<norm4 (v j)) := by
    rw [x30,x31,(rec _ hj).2.1,(rec _ (by omega)).2.1,BitVec.slt_eq_decide,
      toInt_W64 (norm_cap_fit (rec _ hj).2.2),toInt_W64 (norm_cap_fit (rec _ (by omega)).2.2)]
  by_cases h : norm4 (v (j+1))<norm4 (v j)
  · let w := u.setPC (pcAt 109)
    have e1 : GuardedRuns regions u w 1 1 :=
      step_bge_false (idx:=108) (rs1:=.x30) (rs2:=.x31) (by decide) pc0 rfl (by rw [cmp]; exact decide_eq_true h)
    let z := (w.setReg .x1 (pcAt 110)).setPC (pcAt 128)
    have e2 : GuardedRuns regions w z 1 1 :=
      step_jal (idx:=109) (by decide) rfl rfl (by decide)
    obtain ⟨_,z1,fz,mz⟩ := reg_write_spec (s:=w) (rd:=.x1) (v:=pcAt 110) (p:=pcAt 128) (by decide)
    have zmem : ∀ a, z.getMem a=s.getMem a := fun a => (mz a).trans (m0 a)
    have zr : RecordMatches z base k v := rec.frame zmem
    have z6 : z.getReg .x6=workAddr base (40*j) := (fz .x6 (by decide)).trans x6
    have z8 : z.getReg .x8=workAddr base (40*(j+1)) := (fz .x8 (by decide)).trans ((f0 .x8 (by decide)).trans h8)
    obtain ⟨t,e3,pc3,f3,le,re,ln,rn,m3⟩ :=
      swap_records_vectors (retIdx:=110) (by rfl) z6 z8 z1 (by decide) safe
        (by omega) (by omega) (by omega) (by omega) (by omega)
        ((fz .x30 (by decide)).trans (x30.trans (zmem (workAddr base (40*(j+1)+32))).symm))
        ((fz .x31 (by decide)).trans (x31.trans (zmem (workAddr base (40*j+32))).symm))
        (by rw [(zr _ (by omega : j<k)).1]; exact (zr j (by omega)).2.1)
        (by rw [(zr _ hj).1]; exact (zr (j+1) hj).2.1)
    have mr : ∀ a ∈ ([40*j+0,40*(j+1)+0,40*j+8,40*(j+1)+8,40*j+16,40*(j+1)+16,40*j+24,40*(j+1)+24,40*j+32,40*(j+1)+32] : List Nat), a∈sortWrites k := by
      intro a ha
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply List.mem_range.mpr <;> omega
    refine ⟨t,24,by rw [if_pos h],e0.thenDo e1 |>.thenDo e2 |>.thenDo e3,by simpa only [if_pos h] using pc3,(f3 .x6 (by decide)).trans z6,?_,?_,?_⟩
    · intro r hr
      have h1 : r≠.x1 := by intro h; subst r; exact hr (by decide)
      have hh : r ∉ ([.x28,.x29] : List Reg) := by
        intro h; apply hr; simp [pairClobber] at h ⊢; tauto
      rw [f3 r hh,fz r h1]
      exact f0 r hr
    · exact (MFrame.empty zmem).comp (m3.weaken mr)
    · rw [compareColumns,if_pos h]
      intro i hi
      by_cases hl : i=j
      · subst i
        rw [swapColumns_left,le,(zr _ hj).1] at *
        exact ⟨rfl,ln,(zr _ hj).2.2⟩
      · by_cases hr : i=j+1
        · subst i
          rw [swapColumns_right,re,(zr j (by omega)).1] at *
          exact ⟨rfl,rn,(zr j (by omega)).2.2⟩
        · rw [swapColumns_other v hl hr]
          have get (a : Nat) (ha : a≤32) :
              workWord t base (40*i+a)=workWord z base (40*i+a) := by
            apply m3.read (by omega)
            · intro o ho
              simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
              rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
            · simp only [List.mem_cons,List.mem_nil_iff,or_false]
              omega
          obtain ⟨ex,nn,cap⟩ := zr i hi
          refine ⟨?_,?_,cap⟩
          · unfold workVec at ex ⊢
            rw [show workWord t base (40*i)=workWord z base (40*i) by simpa only [Nat.add_zero] using get 0 (by decide),get 8 (by decide),get 16 (by decide),get 24 (by decide)]
            exact ex
          · rw [get 32 (by decide),nn]
  · let t := u.setPC (pcAt 113)
    have e1 : GuardedRuns regions u t 1 1 :=
      step_bge_true (idx:=108) (rs1:=.x30) (rs2:=.x31) (by decide) pc0 rfl (by rw [cmp]; exact decide_eq_false h) (by decide)
    refine ⟨t,4,by rw [if_neg h],e0.thenDo e1,by rw [if_neg h]; rfl,x6,f0, (fun a _ => m0 a),?_⟩
    rw [compareColumns,if_neg h]
    exact rec.frame m0


end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.insert_pair_compare
