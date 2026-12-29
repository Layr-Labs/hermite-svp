import Submission.BKZFinalLLLSwap
import Submission.GenFPLLL
import Submission.BKZEnumCost
namespace HermiteSVP.Gen
open HermiteSVP.FP HermiteSVP.BKZ
set_option autoImplicit false
set_option maxHeartbeats 0

noncomputable def axisList (f : Nat → ℝ) : Nat → List ℝ
  | 0 => []
  | n+1 => f n :: axisList f n

theorem axisList_nonneg {f : Nat → ℝ} {n : Nat} (h : ∀ i < n, 0 ≤ f i) :
    ∀ x ∈ axisList f n, 0 ≤ x := by
  induction n with
  | zero => simp [axisList]
  | succ n ih =>
    intro x hx
    simp only [axisList,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact h _ (by omega)
    · exact ih (fun i hi => h i (by omega)) x hx

theorem axisList_mono {f g : Nat → ℝ} {n : Nat} (hf : ∀ i < n, 0 ≤ f i)
    (h : ∀ i < n, f i ≤ g i) (m : Nat) :
    eSym (axisList f n) m ≤ eSym (axisList g n) m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [axisList]
    exact eSym_cons_mono (hf _ (by omega)) (h _ (by omega))
      (axisList_nonneg (fun i hi => (hf i (by omega)).trans (h i (by omega))))
      (ih (fun i hi => hf i (by omega)) (fun i hi => h i (by omega))) m

theorem axisList_eq {f g : Nat → ℝ} {n : Nat} (h : ∀ i < n, f i=g i) :
    axisList f n=axisList g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [axisList,h n (by omega),ih (fun i hi => h i (by omega))]

theorem axisList_pair {f g : Nat → ℝ} {n i : Nat} (hi : 1 ≤ i) (hin : i < n)
    (hf : ∀ j < n, 0 ≤ f j)
    (he : ∀ j < n, j ≠ i-1 → j ≠ i → f j=g j)
    (hs : g i+g (i-1) ≤ f i+f (i-1)) (hp : g i*g (i-1) ≤ f i*f (i-1))
    (m : Nat) : eSym (axisList g n) m ≤ eSym (axisList f n) m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n=i
    · subst n
      have htail : axisList g (i-1)=axisList f (i-1) :=
        axisList_eq (fun j hj => (he j (by omega) (by omega) (by omega)).symm)
      have heq : i=(i-1)+1 := by omega
      simp only [axisList]
      conv_lhs => arg 1; arg 2; rw [heq,axisList]
      conv_rhs => arg 1; arg 2; rw [heq,axisList]
      rw [htail]
      exact eSym_pair_mono (axisList_nonneg (fun j hj => hf j (by omega))) hs hp m
    · simp only [axisList]
      have hEq := he n (by omega) (by omega) (by omega)
      rw [← hEq]
      exact eSym_cons_mono (hf n (by omega)) le_rfl (axisList_nonneg (fun j hj => hf j (by omega)))
        (ih (by omega) (fun j hj => hf j (by omega)) (fun j hj h1 h2 => he j (by omega) h1 h2)) m

noncomputable def paddedAxis {k : Nat} (B : Fin k → Fin k → Int) (R f g : ℝ) (i : Nat) : ℝ :=
  if hi : i < k then f*max 1 (Real.sqrt (R/(gsSqQ B i hi:ℝ)))+g else 0

theorem paddedAxis_nonneg {k : Nat} (B : Fin k → Fin k → Int) (R : ℝ) {f g : ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (i : Nat) : 0 ≤ paddedAxis B R f g i := by
  unfold paddedAxis
  split_ifs
  · positivity
  · norm_num

theorem paddedAxis_same {k : Nat} {B E : Fin k → Fin k → Int} {R f g : ℝ}
    (h : ∀ i (hi : i < k), gsSqQ E i hi=gsSqQ B i hi) :
    paddedAxis B R f g=paddedAxis E R f g := by
  funext i
  unfold paddedAxis
  split_ifs with hi
  · rw [h i hi]
  · rfl

theorem paddedAxis_radius_mono {k : Nat} (B : Fin k → Fin k → Int) (hd : (Matrix.of B).det ≠ 0)
    {R S f g : ℝ} (h : R ≤ S) (hf : 0 ≤ f) (i : Nat) :
    paddedAxis B R f g i ≤ paddedAxis B S f g i := by
  unfold paddedAxis
  split_ifs with hi
  · have hp : (0:ℝ) < (gsSqQ B i hi:ℝ) := by exact_mod_cast (bStar_props B hd i hi).2.1
    gcongr
  · exact le_rfl

theorem trace_first_le {k : Nat} {B E : Fin k → Fin k → Int} (hk : 0 < k)
    (h : LLLGSOTrace B E) : gsSqQ E 0 hk ≤ gsSqQ B 0 hk := by
  induction h with
  | refl => exact le_rfl
  | same he => rw [he]
  | @swap B hd i n d hi hik hden hdel hf =>
    obtain ⟨_,_,_,_,_,hu,_,_,_,he⟩ := bkz_swap_gso_pair B hd hi hik hden hdel hf
    by_cases hi1 : i=1
    · simpa [hi1] using hu
    · rw [he 0 hk (by omega) (by omega)]
  | trans _ _ h1 h2 => exact h2.trans h1

theorem trace_padded_sym {k : Nat} {B E : Fin k → Fin k → Int}
    (h : LLLGSOTrace B E) {R f g : ℝ} (hR : 0 < R) (hf : 0 ≤ f) (hg : 0 ≤ g) (m : Nat) :
    eSym (axisList (paddedAxis E R f g) k) m ≤ eSym (axisList (paddedAxis B R f g) k) m := by
  induction h with
  | refl => exact le_rfl
  | same he => rw [← paddedAxis_same he]
  | @swap B hd i n d hi hik hden hdel hf' =>
    obtain ⟨hx,hy,hu,hv,hyu,hux,hyv,hvx,hp,he⟩ := bkz_swap_gso_pair B hd hi hik hden hdel hf'
    have hbal := bkz_swap_padded_axes (x := (gsSqQ B (i-1) (by omega):ℝ))
      (y := (gsSqQ B i hik:ℝ))
      (u := (gsSqQ (rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩) (i-1) (by omega):ℝ))
      (v := (gsSqQ (rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩) i hik:ℝ)) hR (by exact_mod_cast hx) (by exact_mod_cast hy)
      (by exact_mod_cast hu) (by exact_mod_cast hv) (by exact_mod_cast hyu) (by exact_mod_cast hux)
      (by exact_mod_cast hp) hf hg
    apply axisList_pair hi hik (fun j _ => paddedAxis_nonneg B R hf hg j)
    · intro j hj h1 h2
      unfold paddedAxis
      simp only [dif_pos hj]
      rw [he j hj h1 h2]
    · simpa [paddedAxis,dif_pos hik,dif_pos (show i-1 < k by omega),add_comm] using hbal.1
    · simpa [paddedAxis,dif_pos hik,dif_pos (show i-1 < k by omega),mul_comm] using hbal.2
  | trans _ _ h1 h2 => exact h2.trans h1

#print axioms trace_first_le
#print axioms trace_padded_sym
end HermiteSVP.Gen
