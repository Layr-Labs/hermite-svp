import Submission.IncrementalLoop
import Submission.IncrementalEntry
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open scoped BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 1024
def IncMod (mBase k sb tb a : Nat) : Prop :=
  IncLoopMod mBase k sb tb a ∨ IncSave sb a

/-- Cache update, independent of the mathematical origin of the entries. -/
theorem run_inc_update {regions : MemoryRegions} {s : State} {mBase k i j sb tb : Nat}
    (hm : BufOk regions mBase (k*(k+1)/2*6) true)
    (ht : BufOk regions tb 12 true) (hq : BufOk regions (tb+192) 6 false)
    (ha : BufOk regions (tb+432) 6 true) (hb : BufOk regions (tb+480) 6 true)
    (hh : HdrOk regions sb)
    (hji : j < i) (hik : i < k) (hk8 : k ≤ 8)
    (hm_tb : mBase + k*(k+1)/2*48 ≤ tb ∨ tb+528 ≤ mBase)
    (hm_hdr : mBase + k*(k+1)/2*48 ≤ sb ∨ sb+256 ≤ mBase)
    (ht_hdr : tb+528 ≤ sb ∨ sb+256 ≤ tb)
    (M : Nat → Nat → Int) (q : Int)
    (hfit : ∀ c, c ≤ j → |M i c - M j c * q| < 2^383)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*1896))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096+4*1061))
    (hx9 : s.getReg .x9 = 6#64)
    (hx18 : s.getReg .x18 = 48#64)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (h64 : rdW s (sb+64) = BitVec.ofNat 64 i)
    (h72 : rdW s (sb+72) = BitVec.ofNat 64 j)
    (hqv : getS s (tb+192) 6 = q)
    (hM : ∀ r d, r < k → d ≤ r → getS s (triAddr mBase 6 r d) 6 = M r d) :
    ∃ sf : State, GuardedRunsLe regions s sf (100 + 2000*(k-1)) (100 + 2000*(k-1)) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*1061) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (IncMod mBase k sb tb) ∧
      (∀ r d, r < k → d ≤ r →
        getS sf (triAddr mBase 6 r d) 6 =
          if r=i ∧ d≤j then M r d - M j d * q else M r d) := by
  have hh_lt := hh.lt_pow64
  obtain ⟨se,re,pe,ge,e20,e23,e25,me,e56,e88,e96,e104⟩ :=
    inc_entry hh (by omega : i < 8) (by omega : j < 8) hpc hx18 hx21 hx24 h64 h72
  have heq : getS se (tb+192) 6 = q := by
    rw [me.getS_eq hq.lt_pow64 (fun l hl => by simp only [IncSave]; rcases ht_hdr <;> omega), hqv]
  have heM : ∀ r d, r < k → d ≤ r →
      getS se (triAddr mBase 6 r d) 6 =
        if r=i ∧ d<0 then M r d - M j d*q else M r d := by
    intro r d hr hd
    have hle := triAddr_le_end (mBase:=mBase) (L:=6) hr hd
    have hge := triAddr_ge mBase 6 r d
    rw [me.getS_eq (triAddr_buf hm hr hd).lt_pow64 (fun l hl => by
      simp only [IncSave]; rcases hm_hdr <;> omega), hM r d hr hd]
    simp
  have regKeep (r : Reg) (hr : IsCalleeSaved r) (h20 : r≠.x20) (h23 : r≠.x23) (h25 : r≠.x25) :=
    ge r hr h20 h23 h25
  obtain ⟨sl,rl,pl,gl,ml,lM⟩ := inc_minor_loop hm ht hq ha hb hh hji hik hk8 hm_tb hm_hdr ht_hdr M q hfit
    (j+1) 0 se (by omega) pe
    ((ge .x9 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hx9)
    ((ge .x18 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hx18)
    e20 ((ge .x21 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hx21)
    ((ge .x22 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hx22)
    e23 e25 heq heM
  have hp (off : Nat) (hoff : off=56 ∨ off=88 ∨ off=96 ∨ off=104) :
      rdW sl (sb+off) = rdW se (sb+off) := by
    apply ml (sb+off) (by rcases hoff with rfl|rfl|rfl|rfl <;> omega)
    simp only [IncLoopMod,IncTemp,InRange,MulsHdr]
    rcases hm_hdr <;> rcases ht_hdr <;> rcases hoff with rfl|rfl|rfl|rfl <;> omega
  have hl21 := (gl .x21 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide) (by decide)).trans
      ((ge .x21 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hx21)
  obtain ⟨sf,rf,pf,mf,gf,f20,f23,f25⟩ :=
    inc_exit hh pl hl21 ((hp 56 (by simp)).trans (e56.trans hra))
  refine ⟨sf, ((re.thenDo rl).thenDo rf).mono (by omega) (by omega),pf,?_,?_,?_⟩
  · intro r hr hr1
    by_cases h20 : r=.x20
    · subst r; exact f20.trans ((hp 88 (by simp)).trans e88)
    by_cases h23 : r=.x23
    · subst r; exact f23.trans ((hp 96 (by simp)).trans e96)
    by_cases h25 : r=.x25
    · subst r; exact f25.trans ((hp 104 (by simp)).trans e104)
    exact (gf r hr1 h20 h23 h25).trans ((gl r hr hr1 h20 h23 h25).trans (ge r hr h20 h23 h25))
  · exact (me.mono (fun _ ha => Or.inr ha)).trans ((ml.mono (fun _ ha => Or.inl ha)).trans (MemExcept.of_mem_eq mf _))
  · intro r d hr hd
    rw [show getS sf (triAddr mBase 6 r d) 6 = getS sl (triAddr mBase 6 r d) 6 from getS_congr (fun _ _ => by simp [rdW,MachineState.getMem,mf]),lM r d hr hd]

end HermiteSVP.Gen
