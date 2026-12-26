import Submission.Rank4DispatchGram
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
theorem cvp3_routine_full {regions : MemoryRegions} {s : State} {base : Word} {o : Nat}
    (hpc : s.pc = pcAt 374) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = workAddr base o)
    (safe : ScratchSafe regions base) (rec : TargetOffset o)
    (bounds : Cvp3SearchBounds s base (workAddr base o)) :
    ∃ t, ∃ q q0 q1 q2 : Word, ∃ steps cycles : Nat, steps ≤ 1349 ∧ cycles ≤ 1523 ∧
      GuardedRuns regions s t steps cycles ∧
      t.pc = (if workWord s base 448 = 0#64 then pcAt 95 else pcAt 351) ∧
      FirstCenterGood s base (workAddr base o) q ∧
      SecondCenterGood (entryThirdContext s base (workAddr base o)) (q-1#64) q0 ∧
      SecondCenterGood (entryThirdContext s base (workAddr base o)) ((q-1#64)+1#64) q1 ∧
      SecondCenterGood (entryThirdContext s base (workAddr base o)) ((q-1#64)+2#64) q2 ∧
      bestRecord t base = nineBest (entryBest s (workAddr base o)) (entryThirdContext s base (workAddr base o)) (q-1#64) q0 q1 q2 ∧
      workWord t base (o+0) = selectedWord s base o 0 (bestRecord t base) ∧
      workWord t base (o+8) = selectedWord s base o 8 (bestRecord t base) ∧
      workWord t base (o+16) = selectedWord s base o 16 (bestRecord t base) ∧
      workWord t base (o+24) = selectedWord s base o 24 (bestRecord t base) ∧
      workWord t base (o+32) = (bestRecord t base).cost ∧
      thirdContext t base = entryThirdContext s base (workAddr base o) ∧
      (workWord s base 448 = 0#64 →
        t.getReg .x18 = workWord t base 160 ∧ t.getReg .x19 = workWord t base 168 ∧ t.getReg .x20 = workWord t base 176 ∧
        t.getReg .x21 = workWord t base 184 <<< 1 ∧ t.getReg .x22 = workWord t base 192 <<< 1 ∧ t.getReg .x23 = workWord t base 200 <<< 1 ∧
        t.getReg .x24 = dotWord t base (workAddr base o) 0 ∧ t.getReg .x25 = dotWord t base (workAddr base o) 40 ∧ t.getReg .x26 = dotWord t base (workAddr base o) 80) ∧
      RFrame s t routineClobber ∧ MFrame s t base (routineWrites o) := by
  have record : TargetRecord base (workAddr base o) := by rcases rec with rfl|rfl <;> simp [TargetRecord]
  obtain ⟨u,q,q0,q1,q2,s0,c0,hs0,hc0,r0,p0,e0,e1,e2,e3,ctx,best,f0,g0⟩ := cvp3_search hpc hb ht safe record bounds
  have bu := (f0 .x15 (by decide)).trans hb
  have tu := (f0 .x8 (by decide)).trans ht
  obtain ⟨v,r1,p1,a0,a8,a16,a24,an,f1,g1⟩ := cvp3_apply p0 bu tu safe rec
  have bv := (f1 .x15 (by decide)).trans bu
  have tv := (f1 .x8 (by decide)).trans tu
  obtain ⟨t,s2,c2,hs2,hc2,r2,p2,normal,f2,g2⟩ := cvp3_tail p1 bv tv safe record
  have flag : workWord v base 448 = workWord s base 448 := by
    rw [g1.read_small (off := 448) (by decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide),
      g0.read_small (off := 448) (by decide) (by decide) (by decide)]
  have tm (j : Nat) : workWord t base j = workWord v base j := g2 _ (by simp)
  have btu : bestRecord t base = bestRecord u base := by
    unfold bestRecord
    rw [tm,tm,tm,tm]
    rw [g1.read_small (off := 376) (by decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide),
      g1.read_small (off := 384) (by decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide),
      g1.read_small (off := 392) (by decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide),
      g1.read_small (off := 400) (by decide) (by rcases rec with rfl|rfl <;> decide) (by rcases rec with rfl|rfl <;> decide)]
  have htarget (j : Nat) (h : j<40) : workWord u base (o+j) = workWord s base (o+j) := by
    apply g0.read_small (by rcases rec with rfl|rfl <;> omega) (by decide)
    rcases rec with rfl|rfl <;> simp [searchWrites,firstWrites,q3Writes] <;> omega
  have hpref (j : Nat) (h : j<120) : workWord u base j = workWord s base j := by
    apply g0.read_small (by omega) (by decide)
    simp [searchWrites,firstWrites,q3Writes]; omega
  have apEq (j : Nat) (h : j<32) : appliedWord u base o j = selectedWord s base o j (bestRecord t base) := by
    unfold appliedWord selectedWord
    rw [btu,htarget j (by omega),hpref j (by omega),hpref (40+j) (by omega),hpref (80+j) (by omega)]
  refine ⟨t,q,q0,q1,q2,s0+49+s2,c0+61+c2,by omega,by omega,r0.thenDo r1 |>.thenDo r2,?_,e0,e1,e2,e3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [flag] at p2
  · rwa [btu]
  · rw [tm,a0,apEq 0 (by decide)]
  · rw [tm,a8,apEq 8 (by decide)]
  · rw [tm,a16,apEq 16 (by decide)]
  · rw [tm,a24,apEq 24 (by decide)]
  · rw [tm,an,btu]
  · have g1read (off : Nat) (hoff : off<464) (hn : off∉applyWrites o) :
        workWord v base off=workWord u base off := by
      exact g1.read_small hoff (by rcases rec with rfl|rfl <;> decide) hn
    unfold thirdContext workWide
    simp only [tm]
    have aux (off : Nat) (hoff : off∈([160,168,176,184,192,200,208,216,224,232,240,248] : List Nat)) :
        workWord v base off = workWord u base off := by
      apply g1read
      · simp at hoff; omega
      · rcases rec with rfl|rfl <;> simp [applyWrites] at hoff ⊢ <;> omega
    rw [aux 160 (by decide),aux 168 (by decide),aux 176 (by decide),aux 184 (by decide),
      aux 192 (by decide),aux 200 (by decide),aux 208 (by decide),aux 216 (by decide),
      aux 224 (by decide),aux 232 (by decide),aux 240 (by decide),aux 248 (by decide)]
    exact ctx
  · intro hn
    have hv : workWord v base 448 = 0#64 := flag.trans hn
    have restore := normal hv
    have dots (j : Nat) : dotWord t base (workAddr base o) j = dotWord v base (workAddr base o) j := by
      unfold dotWord workWord
      have mm : ∀ a, t.getMem a = v.getMem a := fun a => g2 a (by simp)
      simp only [mm]
    rw [tm,tm,tm,tm,tm,tm,dots,dots,dots]
    exact restore
  · exact f0.comp f1 |>.comp f2
  · exact (g0.comp g1 |>.comp g2).weaken (by intro o h; simpa [routineWrites] using h)


end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_routine_full
