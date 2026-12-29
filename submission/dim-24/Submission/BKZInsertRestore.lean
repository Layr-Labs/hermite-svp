import Submission.BKZInsertPrefix
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0

/-- The suffix after the insertion cannot have larger GSO squares:
the new prefix contains all the old preceding rows. -/
theorem insertBasis_suffix_gso_le {k t : Nat} (B : Fin k → Fin k → Int)
    (a : Fin (k+1)) (x : Fin k → Int) (ht : t < k) (ha : a.val ≤ t) :
    gsSqQ (padRows (insertBasis B a x)) (t+1) (by omega) ≤ gsSqQ B t ht := by
  rw [pad_insert_eq]
  let P := padBasis B
  let v : Fin (k+1) → Int := fun r => ∑ i : Fin k, x i * P i.castSucc r
  have hs := depInsert_span_le P a.val v ha (by omega : t+1<k+1)
  have he : depInsertRow P a.val v ⟨t+1,by omega⟩ = P ⟨t,by omega⟩ := by
    simp [depInsertRow,show ¬t+1<a.val by omega,show t+1≠a.val by omega]
  have hm := dep_gso_min (depInsertRow P a.val v) (t+1) (by omega)
    (bStar P t (by omega)) (by rw [he]; exact hs (dep_residual_mem P t (by omega)))
  exact hm.trans_eq (gsSqQ_pad_prefix B P (fun _ => rfl) t ht)

theorem prefix_volume_eq_of_suffix_le {k l : Nat} {B E : Fin k → Fin k → Int}
    (hl : l ≤ k) (hdet : (Matrix.of B).det ≠ 0) (he : (Matrix.of E).det ≠ 0)
    (hfull : SameRowLat E B)
    (hp : bD (gramMat E) l ≤ bD (gramMat B) l)
    (hs : ∀ t (ht : t<k), l≤t → gsSqQ E t ht ≤ gsSqQ B t ht) :
    bD (gramMat E) l = bD (gramMat B) l := by
  have hfull' : SameRowLat (cutRows E k) (cutRows B k) := by
    have hc (X : Fin k → Fin k → Int) : cutRows X k = X := by
      funext i j; simp [cutRows,i.isLt]
    rwa [hc E,hc B]
  have hf := prefix_gram_equal (le_refl k) hfull'
  have hprod (X : Fin k → Fin k → Int) :
      (bD (gramMat X) k : ℚ) = (bD (gramMat X) l : ℚ) *
        ∏ i : Fin (k-l), gsSqQ X (l+i.val) (by omega) := by
    have h := dep_bD_eq_prod_gsSqQ_all X (le_refl k)
    have hsplit : k = l+(k-l) := by omega
    rw [dep_bD_eq_prod_gsSqQ_all X hl]
    conv_lhs => rw [h]
    -- split the full product at l
    have hcast : ∏ i : Fin k, gsSqQ X i.val i.isLt =
        ∏ i : Fin (l+(k-l)), gsSqQ X i.val (by omega) := by
      let f : Nat → ℚ := fun t => if ht : t < k then gsSqQ X t ht else 0
      have h1 := Fin.prod_univ_eq_prod_range f k
      have h2 := Fin.prod_univ_eq_prod_range f (l+(k-l))
      rw [← hsplit] at h2
      have ha : ∏ i : Fin k, gsSqQ X i.val i.isLt = ∏ i : Fin k, f i.val := by simp [f]
      have hb : ∏ i : Fin (l+(k-l)), gsSqQ X i.val (by omega) = ∏ i : Fin (l+(k-l)), f i.val := by
        apply Finset.prod_congr rfl
        intro i _
        simp [f,show i.val<k by omega]
      rw [ha,hb,h1,Fin.prod_univ_eq_prod_range,← hsplit]
    rw [hcast,Fin.prod_univ_add]
    rfl
  have hsprod : (∏ i : Fin (k-l), gsSqQ E (l+i.val) (by omega)) ≤
      ∏ i : Fin (k-l), gsSqQ B (l+i.val) (by omega) := by
    exact Finset.prod_le_prod₀ (fun i _ => (bStar_props E he _ (by omega)).2.1.le)
      (fun i _ => hs _ (by omega) (by omega))
  have hspos : 0 < ∏ i : Fin (k-l), gsSqQ B (l+i.val) (by omega) :=
    Finset.prod_pos fun i _ => (bStar_props B hdet _ (by omega)).2.1
  have hEpos : (0:ℚ) ≤ bD (gramMat E) l := by
    rw [dep_bD_eq_prod_gsSqQ_all E hl]
    exact Finset.prod_nonneg fun i _ => (bStar_props E he _ (by omega)).2.1.le
  have hEq : (bD (gramMat E) k : ℚ) = bD (gramMat B) k := by exact_mod_cast hf
  rw [hprod E,hprod B] at hEq
  have hh := mul_le_mul_of_nonneg_left hsprod hEpos
  rw [hEq] at hh
  have hge := le_of_mul_le_mul_right hh hspos
  exact le_antisymm hp (by exact_mod_cast hge)

/-- After the machine has reconstructed the enlarged basis, call the
actual dependent LLL routine and recover a full-rank square basis and
a valid ordinary Cholesky invariant. The only remaining numerical
preconditions here are the inserted-row norm and GSO bounds. -/
theorem run_bkz_insert_restore {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (hk : k ≤ 24)
    (B : Fin k → Fin k → Int) (a : Fin (k+1)) (x : Fin k → Int)
    {s : State} {ret l : Nat} (hret : 4096+4*ret < 2^64) (hl : l ≤ k) (ha : a.val < l+1)
    (hxs : ∀ i : Fin k, l ≤ i.val → x i = 0)
    (hdet : (Matrix.of B).det ≠ 0)
    (hlim : lay.btmpBase < 2^63)
    (hnreg : lay.ctrl3 = BitVec.ofNat 64 (l+1)) (hmreg : lay.ctrl4 = BitVec.ofNat 64 (k+1))
    (hrow : ∃ c : Fin k, insertBasis B a x ⟨0,by omega⟩ c ≠ 0)
    (hrows : ∀ r (hr : r < k+1), rowSqQ (padRows (insertBasis B a x)) r hr ≤ fpParamsBKZ.S1^2)
    (hgs : ∀ r (hr : r < k+1), gsSqQ (padRows (insertBasis B a x)) r hr ≤ fpParamsBKZ.M_sq_0)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*1981))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096+4*ret)) (hregs : RectRegs lay s)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = insertBasis B a x ⟨r,hr⟩ ⟨c,hc⟩) :
    ∃ (sf : State) (E : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int),
      GuardedRunsLe regions s sf (cyRectRoutine k) (cyRectRoutine k) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*ret) ∧ RectRegs (RectAfterLayout lay (l+1)) sf ∧
      MemExcept s sf (fun p => RectEntryMod lay p ∨ RectLoopMod lay p) ∧
      SameRowLat E B ∧ (Matrix.of E).det.natAbs = (Matrix.of B).det.natAbs ∧
      FPCholeskyInv E MU D l FP_P fpParamsBKZ.alpha ∧
      (∀ r (hr : r < k), gsSqQ E r hr ≤ fpParamsBKZ.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ E r hr ≤ fpParamsBKZ.S1^2) ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = E ⟨r,hr⟩ ⟨c,hc⟩) ∧
      (∀ j < l, getS sf (lay.dAddr j) FP_L_W = D j) ∧
      (∀ i j, i < l → j < i → getS sf (lay.muAddr i j) FP_L_MU = MU i j) ∧
      (∀ t (ht : t < k), l ≤ t → E ⟨t,ht⟩ = insertBasis B a x ⟨t+1,by omega⟩) ∧
      (∀ t ≤ k, (bD (gramMat E) t : ℚ) ≤ compressedPrefix (padRows (insertBasis B a x)) t) ∧
      (∀ t ≤ k, a.val ≤ t → (∀ i : Fin k, t ≤ i.val → x i = 0) →
        bD (gramMat E) t ≤ bD (gramMat B) t) ∧
      (∀ t, l ≤ t → t ≤ k → bD (gramMat E) t = bD (gramMat B) t) := by
  obtain ⟨sf,C,MU,D,rf,hpcf,invf,hm,hlat,hcut,hsuff,hTail,hpref,hext⟩ :=
    run_rect_lll_routine lay hk (insertBasis B a x) hret (by omega) hlim hnreg hmreg
      hrow hrows hgs (insertBasis_rank B a x hdet) (insertBasis_prefix_dependent B a x hl ha hxs)
      hpc hra hregs htone hB
  have hz : ∀ i, C i (Fin.last k) = 0 := by
    intro i; rw [← invf.pad]; simp [padRows]
  let E := unpadBasis C
  have hlatt : SameRowLat E B :=
    unpad_sameRowLat B E (by rw [unpad_cut C hz]; exact sameRowLat_trans hcut (insertBasis_sameRowLat B a x))
  have ⟨hdetE,hdabs⟩ := sameRowLat_det hlatt hdet
  have hchol : DepCholeskyInv C MU D l FP_P fpParamsBKZ.alpha := by simpa using invf.chol
  have he : ∀ i : Fin k, C i.castSucc = padBasis E i.castSucc := by
    intro i; rw [unpad_cut C hz]; simp [cutRows,i.isLt]
  have hExt : ∀ t ≤ k, a.val ≤ t → (∀ i : Fin k, t ≤ i.val → x i = 0) → bD (gramMat E) t ≤ bD (gramMat B) t := by
    intro t ht hat hxs'
    have hz' := insertBasis_prefix_dependent B a x ht (by omega) hxs'
    obtain ⟨A,hA,hAle⟩ := hext t ht hz'
    have hlatt' := sameRowLat_trans hA (insertBasis_cut_eq B a x ht hat hxs')
    rw [prefix_gram_equal (by omega : t ≤ k+1) hlatt',bD_pad_prefix B (padBasis B) ht (fun _ => rfl)] at hAle
    rwa [bD_pad_prefix E C ht he] at hAle
  refine ⟨sf,E,MU,D,rf,hpcf,invf.regs,hm,hlatt,hdabs,unpad_cholesky C hl hz hchol hdetE,
    ?_,?_,invf.tone,?_,?_,?_,?_,?_,hExt,?_⟩
  · intro r hr
    rw [← gsSqQ_pad_prefix E C he r hr]
    exact invf.gs r (by omega)
  · intro r hr
    rw [← rowSqQ_pad_prefix E C he r hr]
    exact invf.rows r (by omega)
  · intro r c hr hc
    exact invf.bmem r c (by omega) hc
  · intro j hj; exact invf.dmem j (by omega)
  · intro i j hi hj; exact invf.mumem i j (by omega) hj
  · intro t ht hlt; funext c
    have he := congrFun (hTail t ht (by omega)) c.castSucc
    simpa [E,unpadBasis,padRows] using he
  · intro t ht
    rw [← compressedPrefix_pad_eq E C ht he hdetE]
    exact hpref t
  · intro t hlt htk
    apply prefix_volume_eq_of_suffix_le htk hdet hdetE hlatt
      (hExt t htk (by omega) (fun i hi => hxs i (by omega)))
    intro u hu htu
    rw [← gsSqQ_pad_prefix E C he u hu,hsuff u hu (by omega)]
    exact insertBasis_suffix_gso_le B a x hu (by omega)

#print axioms run_bkz_insert_restore
end HermiteSVP.Gen
