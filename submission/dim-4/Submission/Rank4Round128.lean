import Submission.Rank4ScaleLoop
import Submission.Rank4WideMore

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def magnitude128 (s : State) : Nat :=
  if 2^127 ≤ num128 s then 2^128 - num128 s else num128 s

def signFlag (s : State) : Word :=
  if 2^127 ≤ num128 s then 1#64 else 0#64

theorem abs128_spec {regions : MemoryRegions} (s : State) (hpc : s.pc = pcAt 728) :
    ∃ t : State, ∃ steps : Nat, steps ≤ 6 ∧ GuardedRuns regions s t steps steps ∧
      t.pc = pcAt 734 ∧ num128 t = magnitude128 s ∧ den128 t = den128 s ∧
      t.getReg .x17 = signFlag s ∧
      (∀ r : Reg, r ∉ ([.x6,.x17,.x27,.x28] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  have cmp : (s.getReg .x28).slt 0#64 = decide (2^127 ≤ num128 s) := wide_sign _ _
  by_cases hn : 2^127 ≤ num128 s
  · have hc : ((if (s.getReg .x28).slt 0#64 then 1#64 else 0#64) == 0#64) = false := by rw [cmp]; simp only [decide_eq_true hn, ite_true] <;> decide
    obtain ⟨t,run,pc,_,sgn,lown,highn,frame,mem⟩ := round128_neg (regions := regions) hpc hc
    refine ⟨t,6,by decide,run,pc,?_,?_,?_,frame,mem⟩
    · unfold num128 magnitude128
      rw [lown,highn,if_pos hn]
      apply wide_neg
      unfold num128 at hn; omega
    · unfold den128; rw [frame .x30 (by decide),frame .x29 (by decide)]
    · simpa [signFlag,cmp,hn] using sgn
  · have hc : ((if (s.getReg .x28).slt 0#64 then 1#64 else 0#64) == 0#64) = true := by rw [cmp]; simp only [decide_eq_false hn, Bool.false_eq_true, ite_false] <;> decide
    obtain ⟨t,run,pc,sgn,frame,mem⟩ := round128_nonneg (regions := regions) hpc hc
    refine ⟨t,2,by decide,run,pc,?_,?_,?_,?_,mem⟩
    · unfold num128 magnitude128
      rw [frame .x28 (by decide),frame .x27 (by decide),if_neg hn]
      rfl
    · unfold den128; rw [frame .x30 (by decide),frame .x29 (by decide)]
    · simpa [signFlag,cmp,hn] using sgn
    · intro r hr
      apply frame r
      simp at hr ⊢
      tauto

/-- The nonzero divisor and no-overflow conditions at the final divide site. -/
theorem divide128_spec {regions : MemoryRegions} (s : State) {retIdx : Nat}
    (hret : retIdx < 755) (hpc : s.pc = pcAt 748) (hra : s.getReg .x1 = pcAt retIdx)
    (hn : num128 s < 2^62) (hd : den128 s < 2^62) (hd0 : 0 < den128 s) :
    ∃ t : State, ∃ steps cycles : Nat, steps ≤ 7 ∧ cycles ≤ 10 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt retIdx ∧
      t.getReg .x31 =
        (if s.getReg .x17 = 0#64 then
          BitVec.ofNat 64 ((num128 s + (den128 s-1)/2) / den128 s)
        else 0#64 - BitVec.ofNat 64 ((num128 s + (den128 s-1)/2) / den128 s)) ∧
      (∀ r : Reg, r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  have hnl : (s.getReg .x27).toNat = num128 s := (wide_low hn).2
  have hdl : (s.getReg .x29).toNat = den128 s := (wide_low hd).2
  have hw := divide_word_exact (s.getReg .x27) (s.getReg .x29) (by omega) (by omega) (by omega)
  rw [hnl,hdl] at hw
  change (rv64_divu (s.getReg .x27 + ((s.getReg .x29 + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat)) (s.getReg .x29)).toNat = _ at hw
  have hword : rv64_divu (s.getReg .x27 + ((s.getReg .x29 + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat))
        (s.getReg .x29) = BitVec.ofNat 64 ((num128 s + (den128 s-1)/2) / den128 s) := by
    apply BitVec.eq_of_toNat_eq
    rw [hw,BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by rw [← hw]; exact BitVec.isLt _)).symm
  by_cases hs : s.getReg .x17 = 0#64
  · have hc : (s.getReg .x17 == 0#64) = true := by simp [hs]
    obtain ⟨t,run,pc,hq,frame,mem⟩ := divide128_nonneg (regions := regions) hret hra hpc hc
    refine ⟨t,6,9,by decide,by decide,run,pc,?_,?_,mem⟩
    · rw [hq,if_pos hs]; exact hword
    · intro r hr; exact frame r (by simpa using hr)
  · have hc : (s.getReg .x17 == 0#64) = false := by simp [hs]
    obtain ⟨t,run,pc,hq,frame,mem⟩ := divide128_neg (regions := regions) hret hra hpc hc
    refine ⟨t,7,10,by decide,by decide,run,pc,?_,?_,mem⟩
    · rw [hq,if_neg hs]; rw [hword]
    · intro r hr; exact frame r (by simpa using hr)

/-- If the true ratio is at most 2^23, division after scaling is nonzero. -/
theorem scaled_den_positive (N D k : Nat) (hd : 0 < D) (hr : N ≤ 8388608*D)
    (hm : k > 0 → 2^54 ≤ N / 256^k ∨ 2^54 ≤ D / 256^k) :
    0 < D / 256^k := by
  by_cases hk : k = 0
  · simp [hk,hd]
  · have hmax := hm (by omega)
    have hF : 0 < 256^k := by positivity
    by_contra hn
    have hDlt : D < 256^k := by simpa using (Nat.div_lt_iff_lt_mul hF).mp (by omega : D / 256^k < 1)
    have hNlt : N < 8388608 * 256^k := hr.trans_lt (Nat.mul_lt_mul_of_pos_left hDlt (by decide))
    have hnd := (Nat.div_lt_iff_lt_mul hF).mpr hNlt
    omega

/-- Certified exact-image execution of the complete signed two-word quotient
    subroutine. This is a local theorem: the CVP3 callers must still prove
    their numerator-to-denominator ratio fits the stated bound. -/
theorem round128_spec {regions : MemoryRegions} (s : State) {retIdx : Nat}
    (hret : retIdx < 755) (hpc : s.pc = pcAt 728) (hra : s.getReg .x1 = pcAt retIdx)
    (hd : 0 < den128 s) (hr : magnitude128 s ≤ 8388608 * den128 s) :
    ∃ t : State, ∃ k steps cycles : Nat, k ≤ 9 ∧ steps ≤ 144 ∧ cycles ≤ 147 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt retIdx ∧
      0 < den128 s / 256^k ∧
      (k > 0 → 2^54 ≤ magnitude128 s / 256^k ∨ 2^54 ≤ den128 s / 256^k) ∧
      t.getReg .x31 =
        (let np := magnitude128 s / 256^k
         let dp := den128 s / 256^k
         let q := BitVec.ofNat 64 ((np + (dp-1)/2) / dp)
         if 2^127 ≤ num128 s then 0#64-q else q) ∧
      (∀ r : Reg, r ∉ ([.x6,.x17,.x27,.x28,.x29,.x30,.x31] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨v,j,hj,run,pc,hnum,hden,hsgn,frame,mem⟩ := abs128_spec (regions := regions) s hpc
  obtain ⟨w,k,hk,run',pc',hnum',hden',smalln,smalld,hmax,frame',mem'⟩ :=
    scale_loop_max9 (regions := regions) v pc
  have hn_eq : num128 w = magnitude128 s / 256^k := by rw [hnum',hnum]
  have hd_eq : den128 w = den128 s / 256^k := by rw [hden',hden]
  have hs : 0 < den128 w := by
    rw [hd_eq]
    apply scaled_den_positive _ _ _ hd hr
    simpa [hn_eq,hd_eq] using hmax
  have hra' : w.getReg .x1 = pcAt retIdx := by rw [frame' .x1 (by decide),frame .x1 (by decide),hra]
  have hsgn' : w.getReg .x17 = signFlag s := by rw [frame' .x17 (by decide),hsgn]
  obtain ⟨t,l,c,hl,hc,run'',pc'',out,frm,mem''⟩ :=
    divide128_spec (regions := regions) w hret pc' hra' smalln smalld hs
  refine ⟨t,k,j+(14*k+5)+l,j+(14*k+5)+c,hk,by omega,by omega,
    (run.thenDo run').thenDo run'',pc'',by omega,?_,?_,?_,?_⟩
  · simpa [hn_eq,hd_eq] using hmax
  · rw [out,hn_eq,hd_eq,hsgn']
    unfold signFlag
    by_cases h : 2^127 ≤ num128 s
    · simp only [h, ite_true, if_neg (by decide : (1#64) ≠ 0#64)]
    · simp only [h, ite_false, ite_true]
  · intro r hh
    have h31 : r ≠ .x31 := by intro h; apply hh; simp [h]
    have hframe' : r ∉ ([.x6,.x27,.x28,.x29,.x30,.x31] : List Reg) := by
      simp at hh ⊢; tauto
    have hframe : r ∉ ([.x6,.x17,.x27,.x28] : List Reg) := by
      simp at hh ⊢; tauto
    rw [frm r h31,frame' r hframe',frame r hframe]
  · intro a; rw [mem'',mem',mem]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.round128_spec
