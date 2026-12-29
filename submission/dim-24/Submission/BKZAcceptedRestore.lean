import Submission.BKZInsertPreconditions
import Submission.BKZInsertRestore
namespace HermiteSVP.Gen
open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0

/-- The selected nonzero block vector has nonzero first row if inserted
at index zero. If inserted later, the old first row is unchanged. -/
theorem accepted_first_row {k l a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D x : Nat → Int} (hk : k ≤ 24) (hq : 1 ≤ q)
    (haq : a+q ≤ k) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hx : ∃ t < q, x t ≠ 0) :
    ∃ c : Fin k, insertBasis B ⟨a,by omega⟩ (blockCoeff a q x) ⟨0,by omega⟩ c ≠ 0 := by
  let C := padRows (insertBasis B ⟨a,by omega⟩ (blockCoeff a q x))
  by_contra hn
  push_neg at hn
  have hz : C ⟨0,by omega⟩ = 0 := by
    funext c
    by_cases hc : c.val < k
    · simpa [C,padRows,hc] using hn ⟨c.val,hc⟩
    · simp [C,padRows,hc]
  have hs : bStar C 0 (by omega) = 0 := by
    funext c
    rw [bStar]
    simp
    exact congrFun hz c
  have hg : gsSqQ C 0 (by omega) = 0 := by simp [gsSqQ,hs,gsDot]
  by_cases ha : a = 0
  · subst a
    have hh := insertBasis_projected_norm B x haq (by omega : 0 < k+1)
    change gsSqQ C 0 (by omega) = _ at hh
    rw [hg] at hh
    have hpos := proj_nonzero_lower (by omega : k ≤ 32) haq hp inv hx
    rw [← hh] at hpos
    norm_num at hpos
  · have he : C ⟨0,by omega⟩ = padBasis B ⟨0,by omega⟩ := by
      simp [C,pad_insert_eq,depInsertRow,show 0 < a by omega]
    have he' : bStar C 0 (by omega) = bStar (padBasis B) 0 (by omega) := by
      funext r
      rw [bStar,bStar,he]
      simp
    have hh : gsSqQ C 0 (by omega) = gsSqQ B 0 (by omega) := by
      unfold gsSqQ
      rw [he']
      exact gsSqQ_pad_prefix B (padBasis B) (fun _ => rfl) 0 (by omega)
    rw [hg] at hh
    have hpos := (bStar_props B inv.hdet 0 (by omega)).2.1
    linarith

/-- The actual dependent-LLL call, with all numerical insertion
preconditions discharged from the selected exact projected oracle result.
The result restores the ordinary 2^30 row bound, ready for another block. -/
theorem run_bkz_accepted_restore {regions : MemoryRegions} {k inL outL l a q ret : Nat}
    (lay : RectLayout regions k inL outL) {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D x : Nat → Int} {s : State}
    (hk : k ≤ 24) (hq : 1 ≤ q) (hb : q ≤ 19) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ fpParams32.S1^2)
    (hx : ∃ t < q, x t ≠ 0)
    (htree : fpRho FP_P MU D a q x < fpRem0 (D a))
    (hmin : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      fpRho FP_P MU D a q y < fpRem0 (D a) →
      fpRho FP_P MU D a q x ≤ fpRho FP_P MU D a q y)
    (haccept : 1000*fpRho FP_P MU D a q x < 999*D a)
    (hret : 4096+4*ret < 2^64) (hlim : lay.btmpBase < 2^63)
    (hnreg : lay.ctrl3 = BitVec.ofNat 64 (l+1)) (hmreg : lay.ctrl4 = BitVec.ofNat 64 (k+1))
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*1981))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096+4*ret)) (hregs : RectRegs lay s)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B =
      insertBasis B ⟨a,by have := inv.hi; omega⟩ (blockCoeff a q x) ⟨r,hr⟩ ⟨c,hc⟩) :
    ∃ (sf : State) (E : Fin k → Fin k → Int) (MU' : Nat → Nat → Int) (D' : Nat → Int),
      GuardedRunsLe regions s sf (cyRectRoutine k) (cyRectRoutine k) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*ret) ∧ RectRegs (RectAfterLayout lay (l+1)) sf ∧
      MemExcept s sf (fun p => RectEntryMod lay p ∨ RectLoopMod lay p) ∧
      SameRowLat E B ∧ (Matrix.of E).det.natAbs = (Matrix.of B).det.natAbs ∧
      FPCholeskyInv E MU' D' l FP_P fpParams32.alpha ∧
      (∀ r (hr : r < k), gsSqQ E r hr ≤ fpParams32.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ E r hr ≤ fpParams32.S1^2) ∧
      (∀ t (ht : t < k), l ≤ t → E ⟨t,ht⟩ = B ⟨t,ht⟩) ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = E ⟨r,hr⟩ ⟨c,hc⟩) ∧
      (∀ j < l, getS sf (lay.dAddr j) FP_L_W = D' j) ∧
      (∀ i j, i < l → j < i → getS sf (lay.muAddr i j) FP_L_MU = MU' i j) ∧
      (∀ t ≤ a, bD (gramMat E) t ≤ bD (gramMat B) t) ∧
      ((bD (gramMat E) (a+1) : ℚ) ≤ (bD (gramMat B) a : ℚ)*fpProjQForm B a q (by have := inv.hi; omega) x) ∧
      (∀ t ≤ k, a+q ≤ t → bD (gramMat E) t ≤ bD (gramMat B) t) ∧
      (∀ t, l ≤ t → t ≤ k → bD (gramMat E) t = bD (gramMat B) t) := by
  have hl := inv.hi
  have haq : a+q ≤ k := by omega
  have ha : a < k+1 := by omega
  have hcoef := beta19_coeff_bound hk hq hb hp inv hgs htree
  have hrow := accepted_first_row hk hq haq hp inv hx
  have hrow' := insertBasis_row_bound B x haq ha hrows hcoef
  have hgs' := insertBasis_accepted_gso hk hq haq hp inv hgs htree hmin haccept
  have hsupp : ∀ i : Fin k, l ≤ i.val → blockCoeff a q x i = 0 := by
    intro i hi; simp [blockCoeff,show ¬i.val < a+q by omega]
  obtain ⟨sf,E,MU',D',run,hpcf,hregf,hmem,hlat,hdabs,hchol,hgsf,hrowsf,htonef,hBf,hDf,hMUf,hTail,hpref,hext,heq⟩ :=
    run_bkz_insert_restore lay hk B ⟨a,ha⟩ (blockCoeff a q x) hret hl (by change a < l+1; omega)
      hsupp inv.hdet hlim hnreg hmreg hrow hrow' hgs' hpc hra hregs htone hB
  have hTail' : ∀ t (ht : t < k), l ≤ t → E ⟨t,ht⟩ = B ⟨t,ht⟩ := by
    intro t ht hlt
    rw [hTail t ht hlt]
    have hh : (⟨a,ha⟩ : Fin (k+1)) ≤ (⟨t,ht⟩ : Fin k).castSucc := by
      change a ≤ t; omega
    change insertBasis B ⟨a,ha⟩ (blockCoeff a q x) (⟨t,ht⟩ : Fin k).succ = _
    rw [← Fin.succAbove_of_le_castSucc _ _ hh]
    simp [insertBasis]
  have hr' : ∀ t (ht : t < k), rowSqQ E t ht ≤ fpParams32.S1^2 := by
    intro t ht
    by_cases ht' : t < l
    · apply (rowSqQ_reduced_le E hchol.hdet ht fpParams32.hM_pos.le hgsf
        (fun j hj => hchol.hmu t j ht' hj)).trans
      have htQ : (t : ℚ) ≤ FP_N := by exact_mod_cast (show t ≤ FP_N by unfold FP_N; omega)
      apply le_trans _ fpParams32.hM_S1
      gcongr
      exact fpParams32.hM_pos.le
    · rw [rowSqQ_eq_sum,hTail' t ht (by omega),← rowSqQ_eq_sum]
      exact hrows t ht
  refine ⟨sf,E,MU',D',run,hpcf,hregf,hmem,hlat,hdabs,hchol,hgsf,hr',hTail',htonef,hBf,hDf,hMUf,?_,?_,?_,heq⟩
  · intro t ht
    have hh := hpref t (by omega)
    rw [inserted_prefix_early B _ _ ht inv.hdet] at hh
    exact_mod_cast hh
  · have hh := hpref (a+1) (by omega)
    rw [inserted_prefix_new B x haq hq inv.hdet (by
      have hh := proj_nonzero_lower (by omega : k ≤ 32) haq hp inv hx
      exact lt_of_lt_of_le (by positivity) hh)] at hh
    exact hh
  · intro t ht ht'
    exact hext t ht (by change a ≤ t; omega) (fun i hi => by simp [blockCoeff,show ¬i.val < a+q by omega])

#print axioms accepted_first_row
#print axioms run_bkz_accepted_restore
end HermiteSVP.Gen
