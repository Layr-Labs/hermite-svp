import Submission.IncrementalExec
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open scoped BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 1024
-- Frame covering the entire triangular table, but not the quotient or entry save slots.
def IncLoopMod (mBase k sb tb a : Nat) : Prop :=
  InRange a mBase (mBase + k*(k+1)/2*48) ∨ IncTemp sb tb a

theorem inc_minor_loop {regions : MemoryRegions} {mBase k i j sb tb : Nat}
    (hm : BufOk regions mBase (k*(k+1)/2*6) true)
    (ht : BufOk regions tb 12 true) (hq : BufOk regions (tb+192) 6 false)
    (ha : BufOk regions (tb+432) 6 true) (hb : BufOk regions (tb+480) 6 true)
    (hh : HdrOk regions sb)
    (hji : j < i) (hik : i < k) (hk8 : k ≤ 8)
    (hm_tb : mBase + k*(k+1)/2*48 ≤ tb ∨ tb+528 ≤ mBase)
    (hm_hdr : mBase + k*(k+1)/2*48 ≤ sb ∨ sb+256 ≤ mBase)
    (ht_hdr : tb+528 ≤ sb ∨ sb+256 ≤ tb)
    (M : Nat → Nat → Int) (q : Int)
    (hfit : ∀ c, c ≤ j → |M i c - M j c * q| < 2^383) :
    ∀ rem c (s : State), c+rem = j+1 →
    s.pc = BitVec.ofNat 64 (4096+4*1913) →
    s.getReg .x9 = 6#64 →
    s.getReg .x18 = 48#64 →
    s.getReg .x20 = BitVec.ofNat 64 (triAddr mBase 6 i c) →
    s.getReg .x21 = BitVec.ofNat 64 sb →
    s.getReg .x22 = BitVec.ofNat 64 tb →
    s.getReg .x23 = BitVec.ofNat 64 (triAddr mBase 6 j c) →
    s.getReg .x25 = BitVec.ofNat 64 rem →
    getS s (tb+192) 6 = q →
    (∀ r d, r < k → d ≤ r →
      getS s (triAddr mBase 6 r d) 6 =
        if r=i ∧ d<c then M r d - M j d * q else M r d) →
    ∃ sf : State, GuardedRunsLe regions s sf (2000*rem+1) (2000*rem+1) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*1928) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x20 → r ≠ .x23 → r ≠ .x25 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (IncLoopMod mBase k sb tb) ∧
      (∀ r d, r < k → d ≤ r →
        getS sf (triAddr mBase 6 r d) 6 =
          if r=i ∧ d≤j then M r d - M j d * q else M r d) := by
  intro rem
  induction rem with
  | zero =>
    intro c s hrem hpc h9 h18 h20 h21 h22 h23 h25 hqv hM
    obtain ⟨sf, rf, pf, mf, gf⟩ :=
      step_br_ex (regions := regions) (s := s) (idx := 1913) (target := 1928) (by decide) hpc dec_1913
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [h25,getReg_x0]; simp only [beq_self_eq_true, ite_true,hpc]; rfl)
    refine ⟨sf, GuardedRunsLe.of_exact rf, pf, fun r _ _ _ _ _ => gf r, MemExcept.of_mem_eq mf _, ?_⟩
    intro r d hr hd
    rw [show getS sf (triAddr mBase 6 r d) 6 = getS s (triAddr mBase 6 r d) 6 from getS_congr (fun _ _ => by simp [rdW,MachineState.getMem,mf]),
      hM r d hr hd]
    simp only [show (r=i ∧ d<c) ↔ (r=i ∧ d≤j) by omega]
  | succ rem ih =>
    intro c s hrem hpc h9 h18 h20 h21 h22 h23 h25 hqv hM
    have hc : c ≤ j := by omega
    let da := triAddr mBase 6 i c
    let sa := triAddr mBase 6 j c
    have hd := triAddr_buf hm hik (show c ≤ i by omega)
    have hs := triAddr_buf hm (show j < k by omega) hc
    have hda := triAddr_le_end (mBase:=mBase) (L:=6) hik (show c ≤ i by omega)
    have hsa := triAddr_le_end (mBase:=mBase) (L:=6) (show j < k by omega) hc
    have hdag := triAddr_ge mBase 6 i c
    have hsag := triAddr_ge mBase 6 j c
    have hd_tb : da+48 ≤ tb ∨ tb+528 ≤ da := by dsimp [da]; rcases hm_tb <;> omega
    have hs_tb : sa+48 ≤ tb ∨ tb+528 ≤ sa := by dsimp [sa]; rcases hm_tb <;> omega
    have hd_hdr : da+48 ≤ sb ∨ sb+256 ≤ da := by dsimp [da]; rcases hm_hdr <;> omega
    have hs_hdr : sa+48 ≤ sb ∨ sb+256 ≤ sa := by dsimp [sa]; rcases hm_hdr <;> omega
    have hvi : getS s da 6 = M i c := by simp [da,hM i c hik (show c ≤ i by omega)]
    have hvj : getS s sa 6 = M j c := by simp [sa,hM j c (show j < k by omega) hc, show j≠i by omega]
    obtain ⟨u, ru, pu, gu, u20, u23, u25, mu, hcell⟩ :=
      inc_cell hd hs.toRead ht hq ha hb hh hd_tb hs_tb hd_hdr hs_hdr ht_hdr
        (show rem < 8 by omega) hpc h9 h18 h20 h21 h22 h23 h25 (by rw [hvi,hvj,hqv]; exact hfit c hc)
    have hnext (r : Nat) : triAddr mBase 6 r (c+1) = triAddr mBase 6 r c + 48 := by simp [triAddr,triIdx]; omega
    have huq : getS u (tb+192) 6 = q := by
      rw [mu.getS_eq (hq.lt_pow64) (fun l hl => by
        simp only [IncTemp,MulsHdr,InRange]; rcases hd_tb <;> rcases ht_hdr <;> omega), hqv]
    have huM : ∀ r d, r < k → d ≤ r →
      getS u (triAddr mBase 6 r d) 6 =
        if r=i ∧ d<c+1 then M r d - M j d*q else M r d := by
      intro r d hr hd'
      by_cases he : r=i ∧ d=c
      · rcases he with ⟨he1,he2⟩; subst r; subst d
        rw [show triAddr mBase 6 i c = da from rfl, hcell, hvi,hvj,hqv]
        simp
      · have hdis := triAddr_disj (mBase:=mBase) (L:=6) hd' (show c ≤ i by omega)
            (show r ≠ i ∨ d ≠ c by omega)
        have hle := triAddr_le_end (mBase:=mBase) (L:=6) hr hd'
        have hge := triAddr_ge mBase 6 r d
        have hlt := (triAddr_buf hm hr hd').lt_pow64
        rw [mu.getS_eq hlt (fun l hl => by
          simp only [IncTemp,MulsHdr,InRange,da]
          rcases hm_tb <;> rcases hm_hdr <;> rcases hdis <;> omega),
          hM r d hr hd']
        simp only [show (r=i ∧ d<c) ↔ (r=i ∧ d<c+1) by omega]
    obtain ⟨sf,rf,pf,gf,mf,hMf⟩ := ih (c+1) u (by omega) pu
      ((gu .x9 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide) (by decide)).trans h9)
      ((gu .x18 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide) (by decide)).trans h18)
      (by rw [hnext]; exact u20)
      ((gu .x21 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide) (by decide)).trans h21)
      ((gu .x22 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide) (by decide)).trans h22)
      (by rw [hnext]; exact u23) u25 huq huM
    refine ⟨sf,(ru.thenDo rf).mono (by omega) (by omega),pf,
      fun r hr h1 h20 h23 h25 => (gf r hr h1 h20 h23 h25).trans (gu r hr h1 h20 h23 h25),
      (mu.mono (fun a h => by
        rcases h with h|h
        · exact Or.inl (by simp only [InRange,da] at h ⊢; omega)
        · exact Or.inr h)).trans mf,hMf⟩

end HermiteSVP.Gen
