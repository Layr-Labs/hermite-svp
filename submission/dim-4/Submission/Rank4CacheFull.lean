import Submission.Rank4Q3Iteration
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192
/-- Read-only computation of the three target inner products, followed by
    saving all Gram entries and initializing the candidate minimum. -/
theorem gram_entry_full {regions : MemoryRegions} {s : State} {base target : Word}
    (hpc : s.pc = pcAt 374) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = target)
    (safe : ScratchSafe regions base) (record : TargetRecord base target) :
    ∃ t, GuardedRuns regions s t 63 75 ∧ t.pc = pcAt 437 ∧ GramCache t base ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 ∧
      t.getReg .x20 = s.getReg .x20 ∧
      t.getReg .x21 = (s.getReg .x21).sshiftRight 1 ∧
      t.getReg .x22 = (s.getReg .x22).sshiftRight 1 ∧
      t.getReg .x23 = (s.getReg .x23).sshiftRight 1 ∧
      t.getReg .x24 = dotWord s base target 0 ∧
      t.getReg .x25 = dotWord s base target 40 ∧
      t.getReg .x26 = dotWord s base target 80 ∧
      workWord t base 160 = s.getReg .x18 ∧
      workWord t base 168 = s.getReg .x19 ∧
      workWord t base 184 = (s.getReg .x21).sshiftRight 1 ∧
      workWord t base 232 = workWord s target 32 ∧
      workWord t base 376 = workWord s target 32 ∧
      workWord t base 384 = 0#64 ∧ workWord t base 392 = 0#64 ∧ workWord t base 400 = 0#64 ∧
      (∀ r : Reg, r ∉ ([.x21,.x22,.x23,.x24,.x25,.x26,.x30,.x31] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, a ∉ ([workAddr base 160,workAddr base 168,workAddr base 176,workAddr base 184,
        workAddr base 192,workAddr base 200,workAddr base 208,workAddr base 216,workAddr base 224,
        workAddr base 232,workAddr base 376,workAddr base 384,workAddr base 392,workAddr base 400] : List Word) →
        t.getMem a = s.getMem a) := by
  have ts := target_record_safe safe record
  obtain ⟨u,r0,p0,x,f0,m0⟩ := dot4_374 hpc hb ht safe ts
  have bu := (f0 .x15 (by decide)).trans hb
  have tu := (f0 .x8 (by decide)).trans ht
  obtain ⟨v,r1,p1,y,f1,m1⟩ := dot4_389 p0 bu tu safe ts
  have bv := (f1 .x15 (by decide)).trans bu
  have tv := (f1 .x8 (by decide)).trans tu
  obtain ⟨w,r2,p2,z,f2,m2⟩ := dot4_404 p1 bv tv safe ts
  have bw := (f2 .x15 (by decide)).trans bv
  have tw := (f2 .x8 (by decide)).trans tv
  obtain ⟨t,r3,p3,cache,h21,h22,h23,gm160,gm168,_,gm184,_,_,_,_,_,h232,h376,h384,h392,h400,f3,m3⟩ :=
    gram_cache_setup p2 bw tw safe ts record
  have mf : ∀ a, w.getMem a = s.getMem a := fun a => (m2 a).trans ((m1 a).trans (m0 a))
  have du (off : Nat) : dotWord u base target off = dotWord s base target off := by
    unfold dotWord workWord; simp only [m0]
  have dv (off : Nat) : dotWord v base target off = dotWord s base target off := by
    unfold dotWord workWord; simp only [m1,m0]
  have rf (r : Reg) (hr : r ∉ ([.x24,.x25,.x26,.x30,.x31] : List Reg)) : w.getReg r = s.getReg r := by
    have hr0 : r ∉ ([.x30,.x31,.x24] : List Reg) := by simp at hr ⊢; tauto
    have hr1 : r ∉ ([.x30,.x31,.x25] : List Reg) := by simp at hr ⊢; tauto
    have hr2 : r ∉ ([.x30,.x31,.x26] : List Reg) := by simp at hr ⊢; tauto
    rw [f2 r hr2,f1 r hr1,f0 r hr0]
  refine ⟨t,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3,p3,cache,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h384,h392,h400,?_,?_⟩
  · exact (f3 .x18 (by decide)).trans (rf .x18 (by decide))
  · exact (f3 .x19 (by decide)).trans (rf .x19 (by decide))
  · exact (f3 .x20 (by decide)).trans (rf .x20 (by decide))
  · rw [h21,rf .x21 (by decide)]
  · rw [h22,rf .x22 (by decide)]
  · rw [h23,rf .x23 (by decide)]
  · rw [f3 .x24 (by decide),f2 .x24 (by decide),f1 .x24 (by decide),x]
  · rw [f3 .x25 (by decide),f2 .x25 (by decide),y,du]
  · rw [f3 .x26 (by decide),z,dv]
  · rw [gm160,rf .x18 (by decide)]
  · rw [gm168,rf .x19 (by decide)]
  · rw [gm184,rf .x21 (by decide)]
  · unfold workWord at *; rw [h232,mf]
  · unfold workWord at *; rw [h376,mf]
  · intro r hr
    have hr' : r ∉ ([.x21,.x22,.x23,.x30] : List Reg) := by simp at hr ⊢; tauto
    have hrr : r ∉ ([.x24,.x25,.x26,.x30,.x31] : List Reg) := by simp at hr ⊢; tauto
    exact (f3 r hr').trans (rf r hrr)
  · intro a ha; rw [m3 a ha,mf]

/-- The 104-instruction cofactor preparation block performs all Gram
    determinant and numerator arithmetic exactly modulo 2^128, including
    loads/stores; its only writes are the three cofactors and denominator.
    Preconditions are the cached Gram entries and the ABI scratch invariant. -/
theorem cofactor_prepare_full {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 437) (hb : s.getReg .x15 = base)
    (safe : ScratchSafe regions base) (cache : GramCache s base) :
    ∃ t, GuardedRuns regions s t 104 134 ∧ t.pc = pcAt 541 ∧
      accWord t = gramNum s ∧ denWord t = gramDen s ∧ workWide t base 240 = C0 s ∧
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
  refine ⟨t,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4,p4,?_,?_,?_,?_,?_⟩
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
  · unfold workWide workWord; rw [m4,m4,m3,m3]; exact hw0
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

/-- End-to-end local contract for the main projected-coordinate computation:
    exactly the candidate's PC 437..541 followed by its round128 call.
    Result is the signed center in x31 with error at most 0.51; all
    scratch permissions and machine cycles are included. The CVP invariant
    must establish GramCache, GramBounds, positivity and the ratio bound. -/
theorem cofactor_round_call_full {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 437) (hb : s.getReg .x15 = base)
    (safe : ScratchSafe regions base) (cache : GramCache s base) (bounds : GramBounds s)
    (hd : 0 < gramDenI s) (hr : |gramNumI s| ≤ 8388608 * gramDenI s) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 249 ∧ cycles ≤ 282 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 542 ∧
      100*|gramNumI s - (t.getReg .x31).toInt*gramDenI s| ≤ 51*gramDenI s ∧
      workWide t base 240 = C0 s ∧
      (∀ r : Reg, r ∉ ([.x1,.x6,.x7,.x10,.x17,.x27,.x28,.x29,.x30,.x31] : List Reg) →
        t.getReg r = s.getReg r) ∧
      (∀ a, a ∉ ([workAddr base 240,workAddr base 248,workAddr base 256,workAddr base 264,
        workAddr base 272,workAddr base 280,workAddr base 304,workAddr base 312] : List Word) →
        t.getMem a = s.getMem a) := by
  obtain ⟨v,run,pc,hnum,hden,hC0,frame,mem⟩ := cofactor_prepare_full (regions := regions) hpc hb safe cache
  let w := (v.setReg .x1 (pcAt 542)).setPC (pcAt 728)
  have run' : GuardedRuns regions v w 1 1 :=
    step_jal (s := v) (idx := 541) (rd := .x1) (off := 748) (target := pcAt 728)
      (by decide) pc rfl (by decide)
  have sp := reg_write_spec (s := v) (rd := .x1) (v := pcAt 542) (p := pcAt 728) (by decide)
  have hn : accWord w = gramNum s := by
    unfold accWord at *
    rw [sp.2.2.1 .x28 (by decide),sp.2.2.1 .x27 (by decide)]
    exact hnum
  have hd' : denWord w = gramDen s := by
    unfold denWord at *
    rw [sp.2.2.1 .x30 (by decide),sp.2.2.1 .x29 (by decide)]
    exact hden
  obtain ⟨hN,hD⟩ := cofactor_integer_result bounds hd hn hd'
  have positive : 0 < den128 w := by omega
  have ratio : magnitude128 w ≤ 8388608*den128 w := by
    have hh : (magnitude128 w : Int) ≤ 8388608*(den128 w : Int) := by
      rw [← abs_magnitude,hN,hD]; exact hr
    exact_mod_cast hh
  obtain ⟨t,steps,cycles,hst,hcy,run'',pc'',out,frame'',mem''⟩ :=
    round128_error_spec (regions := regions) w (retIdx := 542) (by decide) rfl sp.2.1 positive ratio
  refine ⟨t,104+1+steps,134+1+cycles,by omega,by omega,
    (run.thenDo run').thenDo run'',pc'',?_,?_,?_,?_⟩
  · rw [hN,hD] at out; exact out
  · unfold workWide workWord; rw [mem'',mem'',sp.2.2.2,sp.2.2.2]; exact hC0
  · intro r hh
    have h1 : r ≠ .x1 := by intro h; apply hh; simp [h]
    have hr1 : r ∉ macClobber := by simp [macClobber] at hh ⊢; tauto
    have hr2 : r ∉ ([.x6,.x17,.x27,.x28,.x29,.x30,.x31] : List Reg) := by
      simp at hh ⊢; tauto
    rw [frame'' r hr2,sp.2.2.1 r h1,frame r hr1]
  · intro a ha; rw [mem'' a,sp.2.2.2 a,mem a ha]


end HermiteSVP.Rank4Research
