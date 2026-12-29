import Submission.Tower.TowerTrialHi

/-!
# Full 1-FIFO Product-State Skeleton Operations & Level-3 Lifting (`TowerTrialSkel`)

Provides:
1. `fullSkelEmpty`, `fullSkelEmpty_valid`, `fullArenaPMF_empty`, `fullArenaPMF_low_props`.
2. `fullArenaPMF_push2`, `fullArenaPMF_pop2`, `fullArenaPMF_setOneSlot1`, `idealCosetPMF_isGood`.
3. `idealSample3_full_eval`: lifts `idealSample_hi_eval` at `lvl = 3` to `fullArenaPMF S`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`, zero bare `linarith`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators ENNReal
open Submission.Klein Submission.Math.GaussianPoisson Submission.Math.TowerDistortion

namespace GoodTowerData

variable {cfg : TowerConfig} {sb : Nat} {isShort : (Fin cfg.m → Int) → Bool}
variable (G : GoodTowerData cfg sb isShort)

private theorem pmf_bind_rot {α β γ δ : Type} (a : PMF α) (b : PMF β) (c : PMF γ)
    (f : α → β → γ → PMF δ) :
    a.bind (fun x => b.bind fun y => c.bind fun z => f x y z) =
    c.bind (fun z => a.bind fun x => b.bind fun y => f x y z) :=
  (congrArg (PMF.bind a) (funext fun x => PMF.bind_comm b c (fun y z => f x y z))).trans
    (PMF.bind_comm a c (fun x z => b.bind fun y => f x y z))

private theorem towerArena_ext {m : ℕ} {a b : TowerArenaState m}
    (h1 : ∀ l c, a.oneSlot l c = b.oneSlot l c)
    (h2 : ∀ l c, a.fifo l c = b.fifo l c) : a = b := by
  cases a; cases b; congr 1 <;> funext l c
  · exact h1 l c
  · exact h2 l c

/-- Initial empty full skeleton (all upper 1-slots `3..L_f` empty, FIFO-2 empty, `os1 = none`). -/
noncomputable def fullSkelEmpty : FullSkel cfg :=
  ⟨⟨fun _ _ _ _ => false, fun _ _ _ _ => G.pTop⟩, fun _ => [], fun _ => none⟩

theorem fullSkelEmpty_valid : G.fullSkelValid G.fullSkelEmpty := by
  refine ⟨fun _ _ _ _ h => Bool.noConfusion h,
    fun _ => ⟨Nat.zero_le _, fun _ h => by cases h⟩,
    fun _ _ h => by cases h⟩

theorem fullArenaPMF_empty : fullArenaPMF G.fullSkelEmpty = PMF.pure (TowerArenaState.empty cfg.m) := by
  have hpi_pure : ∀ {α : Type} {N : ℕ} (a : α), piPMF (fun _ : Fin N => PMF.pure a) = PMF.pure (fun _ => a) := by
    intro α N a; induction N with
    | zero => unfold piPMF; congr 1; funext i; exact Fin.elim0 i
    | succ N ih =>
      unfold piPMF; rw [PMF.pure_bind, ih, PMF.pure_map]; congr 1; funext i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero]
      · intro j; simp only [Fin.cons_succ]
  have hhi : hiArenaPMF G.fullSkelEmpty.hi (fun _ => []) (fun _ => none) =
      PMF.pure (TowerArenaState.empty cfg.m) := by
    unfold hiArenaPMF
    have hgen : ∀ (k : ℕ) (ar : TowerArenaState cfg.m),
        (∀ l c, ar.oneSlot l c = none) → (∀ l c, ar.fifo l c = []) →
        buildHiArena G.fullSkelEmpty.hi (fun _ => []) (fun _ => none) k ar =
        PMF.pure (TowerArenaState.empty cfg.m) := by
      intro k; induction k with
      | zero =>
        intro ar h1 h2; unfold buildHiArena; congr 1
        exact towerArena_ext h1 h2
      | succ k ihk =>
        intro ar h1 h2; unfold buildHiArena; dsimp only
        split_ifs with hl
        · have hlvl : G.fullSkelEmpty.hi.lvlPMF (cfg.L_f - k) hl.1 hl.2 = PMF.pure (fun _ => none) := by
            unfold HiSkel.lvlPMF fullSkelEmpty; simp only [Bool.false_eq_true, ↓reduceIte]; exact hpi_pure none
          rw [hlvl, PMF.pure_bind]
          refine ihk _ (fun l' c' => ?_) h2
          dsimp only; split_ifs <;> [rfl; rfl; exact h1 l' c']
        · exact ihk ar h1 h2
    refine hgen _ _ (fun l c => by dsimp only; split_ifs <;> rfl) (fun l c => by dsimp only; split_ifs <;> rfl)
  unfold fullArenaPMF fullSkelEmpty; dsimp only [listPMF]
  rw [hpi_pure ([] : List (Fin cfg.m → ℤ)), PMF.pure_bind]
  have h2 : (fun c => if hc : c < 2 ^ (cfg.desc 2).a then ([] : List (Fin cfg.m → ℤ)) else []) = fun _ => [] :=
    funext fun _ => by split_ifs <;> rfl
  rw [h2]; exact hhi

private theorem listPMF_length_eq {α : Type} : ∀ (ps : List (PMF α)) (xs : List α),
    listPMF ps xs ≠ 0 → xs.length = ps.length
  | [], xs, h => by
    unfold listPMF at h; rw [← PMF.mem_support_iff, PMF.mem_support_pure_iff] at h; subst h; rfl
  | p :: ps, xs, h => by
    unfold listPMF at h; rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at h
    rcases h with ⟨x, _, h2⟩; rw [PMF.mem_support_map_iff] at h2
    rcases h2 with ⟨ys, hys, rfl⟩
    simp only [List.length_cons, listPMF_length_eq ps ys ((PMF.mem_support_iff _ _).mp hys)]

private theorem piPMF_mem_support {α : Type} : ∀ {N : ℕ} (ds : Fin N → PMF α) (f : Fin N → α),
    piPMF ds f ≠ 0 → ∀ c : Fin N, ds c (f c) ≠ 0
  | 0, _, _, _, c => Fin.elim0 c
  | _ + 1, ds, f, hf, c => by
    unfold piPMF at hf; rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hf
    rcases hf with ⟨x, hx, h2⟩; rw [PMF.mem_support_map_iff] at h2
    rcases h2 with ⟨rest, hrest, rfl⟩
    refine Fin.cases ?_ ?_ c
    · simp only [Fin.cons_zero]; exact (PMF.mem_support_iff _ _).mp hx
    · intro j; simp only [Fin.cons_succ]
      exact piPMF_mem_support (fun i => ds i.succ) rest ((PMF.mem_support_iff _ _).mp hrest) j

private theorem hiArenaPMF_low_eq (S : HiSkel cfg) (f2 : Nat → List (Fin cfg.m → ℤ))
    (os1 : Nat → Option (Fin cfg.m → ℤ)) (ar : TowerArenaState cfg.m)
    (har : hiArenaPMF S f2 os1 ar ≠ 0) :
    (∀ c, ar.fifo 2 c = f2 c) ∧ (∀ c, ar.oneSlot 1 c = os1 c) := by
  unfold hiArenaPMF at har
  have hgen : ∀ k a0 a, buildHiArena S f2 os1 k a0 a ≠ 0 →
      (∀ c, a.fifo 2 c = a0.fifo 2 c) ∧ (∀ c, a.oneSlot 1 c = a0.oneSlot 1 c) := by
    intro k; induction k with
    | zero =>
      intro a0 a ha; unfold buildHiArena at ha
      rw [← PMF.mem_support_iff, PMF.mem_support_pure_iff] at ha; subst ha
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k ihk =>
      intro a0 a ha; unfold buildHiArena at ha; dsimp only at ha
      split_ifs at ha with hl
      · rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at ha
        rcases ha with ⟨tbl, _, ha⟩
        have h := ihk _ a ((PMF.mem_support_iff _ _).mp ha)
        refine ⟨h.1, fun c => (h.2 c).trans ?_⟩
        dsimp only; simp only [show (1 : ℕ) ≠ cfg.L_f - k by omega, ↓reduceIte]
      · exact ihk a0 a ha
  have h := hgen _ _ ar har
  exact ⟨fun c => (h.1 c).trans (by simp only [↓reduceIte]),
         fun c => (h.2 c).trans (by simp only [↓reduceIte])⟩

theorem fullArenaPMF_low_props (S : FullSkel cfg) (ar : TowerArenaState cfg.m) (har : fullArenaPMF S ar ≠ 0) :
    (∀ c : Fin (2 ^ (cfg.desc 2).a), (ar.fifo 2 c.val).length = (S.qs2 c).length) ∧
    (∀ c, ar.oneSlot 1 c = S.os1 c) := by
  unfold fullArenaPMF at har
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at har; rcases har with ⟨f2, hf2, har⟩
  have hlow := hiArenaPMF_low_eq S.hi _ S.os1 ar ((PMF.mem_support_iff _ _).mp har)
  refine ⟨fun c => ?_, hlow.2⟩
  rw [hlow.1 c.val]; simp only [c.isLt, ↓reduceDIte]
  exact listPMF_length_eq (S.qs2 c) (f2 c) (piPMF_mem_support _ f2 ((PMF.mem_support_iff _ _).mp hf2) c)

theorem fullArenaPMF_push2 (S : FullSkel cfg) (c : Fin (2 ^ (cfg.desc 2).a)) (p : PMF (Fin cfg.m → ℤ)) :
    (fullArenaPMF S).bind (fun ar => p.map fun w => ar.setFifo 2 c.val (ar.fifo 2 c.val ++ [w])) =
      fullArenaPMF ⟨S.hi, Function.update S.qs2 c (S.qs2 c ++ [p]), S.os1⟩ := by
  have hhi_fifo : ∀ f2 os1 (w : Fin cfg.m → ℤ),
      (hiArenaPMF S.hi f2 os1).map (fun ar => ar.setFifo 2 c.val (ar.fifo 2 c.val ++ [w])) =
      hiArenaPMF S.hi (Function.update f2 c.val (f2 c.val ++ [w])) os1 := fun f2 os1 w => by
    unfold hiArenaPMF
    have hgen : ∀ k ar,
        (buildHiArena S.hi f2 os1 k ar).map (fun a => a.setFifo 2 c.val (a.fifo 2 c.val ++ [w])) =
        buildHiArena S.hi (Function.update f2 c.val (f2 c.val ++ [w])) os1 k
          (ar.setFifo 2 c.val (ar.fifo 2 c.val ++ [w])) := by
      intro k; induction k with
      | zero => intro ar; unfold buildHiArena; rw [PMF.pure_map]
      | succ k ihk =>
        intro ar; unfold buildHiArena; dsimp only
        split_ifs with hl
        · rw [PMF.map_bind]; exact congrArg (PMF.bind _) (funext fun tbl => ihk _)
        · exact ihk ar
    rw [hgen]; congr 1
    refine towerArena_ext (fun _ _ => rfl) (fun l' c' => ?_)
    unfold TowerArenaState.setFifo; dsimp only
    by_cases h1 : l' = 2
    · subst h1; by_cases h2 : c' = c.val
      · subst h2; simp only [and_self, ↓reduceIte, Function.update_self]
      · simp only [h2, and_false, ↓reduceIte, Function.update_of_ne h2]
    · simp only [h1, false_and, ↓reduceIte]
  unfold fullArenaPMF; dsimp only
  simp only [PMF.bind_bind]
  have hstep : ∀ (f2 : Fin (2 ^ (cfg.desc 2).a) → List (Fin cfg.m → ℤ)),
      (hiArenaPMF S.hi (fun x => if hx : x < 2 ^ (cfg.desc 2).a then f2 ⟨x, hx⟩ else []) S.os1).bind
        (fun ar => p.map fun w => ar.setFifo 2 c.val (ar.fifo 2 c.val ++ [w])) =
      (p.map fun w => Function.update f2 c (f2 c ++ [w])).bind fun f2' =>
        hiArenaPMF S.hi (fun x => if hx : x < 2 ^ (cfg.desc 2).a then f2' ⟨x, hx⟩ else []) S.os1 := fun f2 => by
    simp_rw [pmf_map_eq_bind]; rw [PMF.bind_comm, PMF.bind_bind]
    refine congrArg (PMF.bind p) (funext fun w => ?_)
    rw [PMF.pure_bind]
    have h := hhi_fifo (fun x => if hx : x < 2 ^ (cfg.desc 2).a then f2 ⟨x, hx⟩ else []) S.os1 w
    rw [pmf_map_eq_bind] at h
    have hfn : Function.update (fun x => if hx : x < 2 ^ (cfg.desc 2).a then f2 ⟨x, hx⟩ else []) c.val
        ((if hx : c.val < 2 ^ (cfg.desc 2).a then f2 ⟨c.val, hx⟩ else []) ++ [w]) =
        fun x => if hx : x < 2 ^ (cfg.desc 2).a then Function.update f2 c (f2 c ++ [w]) ⟨x, hx⟩ else [] := by
      funext x; by_cases hxc : x = c.val
      · subst hxc; simp only [c.isLt, ↓reduceDIte, Function.update_self]
      · simp only [Function.update_of_ne hxc]; split_ifs with hx
        · rw [Function.update_of_ne (fun h => hxc (congrArg Fin.val h))]
        · rfl
    rw [hfn] at h; exact h
  simp_rw [hstep]; rw [← PMF.bind_bind]
  refine congrArg (fun q : PMF (Fin (2 ^ (cfg.desc 2).a) → List (Fin cfg.m → ℤ)) => q.bind _) ?_
  have hex := piPMF_extract (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (S.qs2 c2)) c ([] : List (Fin cfg.m → ℤ))
  rw [hex]; simp only [PMF.bind_bind, pmf_map_eq_bind, PMF.pure_bind]
  have hupd_f : ∀ xs (f : Fin (2 ^ (cfg.desc 2).a) → List (Fin cfg.m → ℤ)) w,
      Function.update (Function.update f c xs) c (Function.update f c xs c ++ [w]) =
      Function.update f c (xs ++ [w]) := fun xs f w => by rw [Function.update_self, Function.update_idem]
  simp_rw [hupd_f]
  have hcomm_f : ∀ xs,
      ((piPMF (Function.update (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (S.qs2 c2)) c (PMF.pure []))).bind fun f =>
        p.bind fun w => PMF.pure (Function.update f c (xs ++ [w]))) =
      p.bind fun w => (piPMF (Function.update (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (S.qs2 c2)) c (PMF.pure []))).bind
        fun f => PMF.pure (Function.update f c (xs ++ [w])) := fun xs => PMF.bind_comm _ _ _
  simp_rw [hcomm_f]
  have happ := listPMF_append (S.qs2 c) p
  have hupd2 := piPMF_update_eq (Function.update (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (S.qs2 c2)) c (PMF.pure []))
    c (listPMF (S.qs2 c ++ [p]))
  rw [Function.update_idem] at hupd2
  have hfn : Function.update (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (S.qs2 c2)) c (listPMF (S.qs2 c ++ [p])) =
      (fun c2 => listPMF (Function.update S.qs2 c (S.qs2 c ++ [p]) c2)) := funext fun c2 => by
    by_cases h : c2 = c
    · subst h; simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
  rw [hfn] at hupd2; rw [← hupd2, ← happ]
  simp only [PMF.bind_bind, pmf_map_eq_bind, PMF.pure_bind]
  exact pmf_bind_rot (listPMF (S.qs2 c)) p
    (piPMF (Function.update (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (S.qs2 c2)) c (PMF.pure [])))
    (fun xs w f => PMF.pure (Function.update f c (xs ++ [w])))

/-- Popping the head of non-empty FIFO-2 coset `c` splits `fullArenaPMF S` into independent `(wOld ~ p, ar' ~ fullArenaPMF S_pop)`! -/
theorem fullArenaPMF_pop2 (S : FullSkel cfg) (c : Fin (2 ^ (cfg.desc 2).a))
    (p : PMF (Fin cfg.m → ℤ)) (rest : List (PMF (Fin cfg.m → ℤ))) (hqs : S.qs2 c = p :: rest) :
    fullArenaPMF S =
      (fullArenaPMF ⟨S.hi, Function.update S.qs2 c rest, S.os1⟩).bind fun ar =>
        p.map fun wOld => ar.setFifo 2 c.val (wOld :: ar.fifo 2 c.val) := by
  have hhi_cons : ∀ f2 os1 (w : Fin cfg.m → ℤ),
      (hiArenaPMF S.hi f2 os1).map (fun ar => ar.setFifo 2 c.val (w :: ar.fifo 2 c.val)) =
      hiArenaPMF S.hi (Function.update f2 c.val (w :: f2 c.val)) os1 := fun f2 os1 w => by
    unfold hiArenaPMF
    have hgen : ∀ k ar,
        (buildHiArena S.hi f2 os1 k ar).map (fun a => a.setFifo 2 c.val (w :: a.fifo 2 c.val)) =
        buildHiArena S.hi (Function.update f2 c.val (w :: f2 c.val)) os1 k
          (ar.setFifo 2 c.val (w :: ar.fifo 2 c.val)) := by
      intro k; induction k with
      | zero => intro ar; unfold buildHiArena; rw [PMF.pure_map]
      | succ k ihk =>
        intro ar; unfold buildHiArena; dsimp only
        split_ifs with hl
        · rw [PMF.map_bind]; exact congrArg (PMF.bind _) (funext fun tbl => ihk _)
        · exact ihk ar
    rw [hgen]; congr 1
    refine towerArena_ext (fun _ _ => rfl) (fun l' c' => ?_)
    unfold TowerArenaState.setFifo; dsimp only
    by_cases h1 : l' = 2
    · subst h1; by_cases h2 : c' = c.val
      · subst h2; simp only [and_self, ↓reduceIte, Function.update_self]
      · simp only [h2, and_false, ↓reduceIte, Function.update_of_ne h2]
    · simp only [h1, false_and, ↓reduceIte]
  symm; unfold fullArenaPMF; dsimp only
  simp only [PMF.bind_bind]
  have hstep : ∀ (f2 : Fin (2 ^ (cfg.desc 2).a) → List (Fin cfg.m → ℤ)),
      (hiArenaPMF S.hi (fun x => if hx : x < 2 ^ (cfg.desc 2).a then f2 ⟨x, hx⟩ else []) S.os1).bind
        (fun ar => p.map fun w => ar.setFifo 2 c.val (w :: ar.fifo 2 c.val)) =
      (p.map fun w => Function.update f2 c (w :: f2 c)).bind fun f2' =>
        hiArenaPMF S.hi (fun x => if hx : x < 2 ^ (cfg.desc 2).a then f2' ⟨x, hx⟩ else []) S.os1 := fun f2 => by
    simp_rw [pmf_map_eq_bind]; rw [PMF.bind_comm, PMF.bind_bind]
    refine congrArg (PMF.bind p) (funext fun w => ?_)
    rw [PMF.pure_bind]
    have h := hhi_cons (fun x => if hx : x < 2 ^ (cfg.desc 2).a then f2 ⟨x, hx⟩ else []) S.os1 w
    rw [pmf_map_eq_bind] at h
    have hfn : Function.update (fun x => if hx : x < 2 ^ (cfg.desc 2).a then f2 ⟨x, hx⟩ else []) c.val
        (w :: (if hx : c.val < 2 ^ (cfg.desc 2).a then f2 ⟨c.val, hx⟩ else [])) =
        fun x => if hx : x < 2 ^ (cfg.desc 2).a then Function.update f2 c (w :: f2 c) ⟨x, hx⟩ else [] := by
      funext x; by_cases hxc : x = c.val
      · subst hxc; simp only [c.isLt, ↓reduceDIte, Function.update_self]
      · simp only [Function.update_of_ne hxc]; split_ifs with hx
        · rw [Function.update_of_ne (fun h => hxc (congrArg Fin.val h))]
        · rfl
    rw [hfn] at h; exact h
  simp_rw [hstep]; rw [← PMF.bind_bind]
  refine congrArg (fun q : PMF (Fin (2 ^ (cfg.desc 2).a) → List (Fin cfg.m → ℤ)) => q.bind _) ?_
  have hex := piPMF_extract (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (Function.update S.qs2 c rest c2)) c ([] : List (Fin cfg.m → ℤ))
  rw [hex]; simp only [Function.update_self, PMF.bind_bind, pmf_map_eq_bind, PMF.pure_bind]
  simp_rw [Function.update_idem]
  have hcomm_f : ∀ xs,
      ((piPMF (Function.update (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (Function.update S.qs2 c rest c2)) c (PMF.pure []))).bind fun f =>
        p.bind fun w => PMF.pure (Function.update f c (w :: xs))) =
      p.bind fun w => (piPMF (Function.update (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (Function.update S.qs2 c rest c2)) c (PMF.pure []))).bind
        fun f => PMF.pure (Function.update f c (w :: xs)) := fun xs => PMF.bind_comm _ _ _
  simp_rw [hcomm_f]
  have hbase_eq : Function.update (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (Function.update S.qs2 c rest c2)) c (PMF.pure []) =
      Function.update (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (S.qs2 c2)) c (PMF.pure []) := funext fun c2 => by
    by_cases h : c2 = c
    · subst h; simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
  rw [hbase_eq]
  have hupd2 := piPMF_update_eq (Function.update (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (S.qs2 c2)) c (PMF.pure []))
    c (listPMF (p :: rest))
  rw [Function.update_idem] at hupd2
  have hfn : Function.update (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (S.qs2 c2)) c (listPMF (p :: rest)) =
      (fun c2 => listPMF (S.qs2 c2)) := funext fun c2 => by
    by_cases h : c2 = c
    · subst h; simp only [Function.update_self, hqs]
    · simp only [Function.update_of_ne h]
  rw [hfn] at hupd2; rw [← hupd2]
  rw [show listPMF (p :: rest) = p.bind fun x => (listPMF rest).map (x :: ·) from rfl]
  simp only [PMF.bind_bind, pmf_map_eq_bind, PMF.pure_bind]
  exact (PMF.bind_comm (listPMF rest) p _).trans (pmf_bind_rot p (listPMF rest)
    (piPMF (Function.update (fun c2 : Fin (2 ^ (cfg.desc 2).a) => listPMF (S.qs2 c2)) c (PMF.pure [])))
    (fun w xs f => PMF.pure (Function.update f c (w :: xs))))

/-- Updating concrete Level-1 slot `c` commutes cleanly with `fullArenaPMF`! -/
theorem fullArenaPMF_setOneSlot1 (S : FullSkel cfg) (c : ℕ) (v : Option (Fin cfg.m → ℤ)) :
    (fullArenaPMF S).map (fun ar => ar.setOneSlot 1 c v) =
      fullArenaPMF ⟨S.hi, S.qs2, fun c' => if c' = c then v else S.os1 c'⟩ := by
  have hhi : ∀ f2,
      (hiArenaPMF S.hi f2 S.os1).map (fun ar => ar.setOneSlot 1 c v) =
      hiArenaPMF S.hi f2 (fun c' => if c' = c then v else S.os1 c') := fun f2 => by
    unfold hiArenaPMF
    have hgen : ∀ k ar,
        (buildHiArena S.hi f2 S.os1 k ar).map (fun a => a.setOneSlot 1 c v) =
        buildHiArena S.hi f2 (fun c' => if c' = c then v else S.os1 c') k (ar.setOneSlot 1 c v) := by
      intro k; induction k with
      | zero => intro ar; unfold buildHiArena; rw [PMF.pure_map]
      | succ k ihk =>
        intro ar; unfold buildHiArena; dsimp only
        split_ifs with hl
        · rw [PMF.map_bind]; refine congrArg (PMF.bind _) (funext fun tbl => ?_)
          rw [ihk]; congr 1
          refine towerArena_ext (fun l' c' => ?_) (fun _ _ => rfl)
          unfold TowerArenaState.setOneSlot; dsimp only
          by_cases h1 : l' = cfg.L_f - k
          · subst h1; simp only [show cfg.L_f - k ≠ 1 by omega, false_and, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
        · exact ihk ar
    rw [hgen]; congr 1
    refine towerArena_ext (fun l' c' => ?_) (fun _ _ => rfl)
    unfold TowerArenaState.setOneSlot; dsimp only
    by_cases h1 : l' = 1
    · subst h1; simp only [true_and, ↓reduceIte]
    · simp only [h1, false_and, ↓reduceIte]
  unfold fullArenaPMF; dsimp only
  rw [PMF.map_bind]; refine congrArg (PMF.bind _) (funext fun f2 => hhi _)

/-- Exact ideal coset `PMF` has distortion `1`, hence `IsGoodCosetDist l c K` for every `1 ≤ K`! -/
theorem idealCosetPMF_isGood {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f)
    (c : Fin (2 ^ (cfg.desc l).a)) {Kval : ℝ} (hK1 : 1 ≤ Kval) :
    G.IsGoodCosetDist l hl1 hlL c Kval (G.idealCosetPMF l hl1 hlL c) := by
  refine ⟨fun w hw => ?_, ?_⟩
  · unfold idealCosetPMF at hw
    rw [← PMF.mem_support_iff] at hw
    rcases (PMF.mem_support_map_iff _ _ _).mp hw with ⟨u, _, rfl⟩
    exact G.hrep_shift l hl1 hlL c u
  · refine ⟨1, 1, zero_lt_one, le_rfl, by linarith only [hK1], fun u => ?_⟩
    set Rc := ∑' v : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
      gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * v.val j))
    have heq : pmfR (G.idealCosetPMF l hl1 hlL c) (fun j => G.rep l hl1 hlL c j + 2 * u.val j) =
        gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j)) / Rc := by
      unfold pmfR idealCosetPMF
      have hmap : ∀ (pu : PMF {w : Fin cfg.m → ℤ // cfg.lvlMem l w}),
          (pu.map fun v j => G.rep l hl1 hlL c j + 2 * v.val j) (fun j => G.rep l hl1 hlL c j + 2 * u.val j) = pu u :=
        fun pu => by
          rw [PMF.map_apply, tsum_eq_single u (fun u' hu' => by
            have hne : (fun j => G.rep l hl1 hlL c j + 2 * u.val j) ≠ fun j => G.rep l hl1 hlL c j + 2 * u'.val j :=
              fun heq => hu' (Subtype.ext <| funext fun j => by have := congrFun heq j; omega)
            rw [ite_eq_right hne]), ite_eq_left rfl]
      refine (congrArg ENNReal.toReal (hmap _)).trans ?_
      have hRc_pos : 0 < Rc := by
        have hfull := (G.hZ_sum l hlL).summable
        let f : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} :=
          fun v => ⟨fun j => G.rep l hl1 hlL c j + 2 * v.val j, (G.hrep_shift l hl1 hlL c v).1⟩
        have hinj : Function.Injective f := fun v1 v2 heq =>
          Subtype.ext <| funext fun j => by have := congrFun (congrArg Subtype.val heq) j; dsimp only [f] at this; omega
        have hsc := Summable.comp_injective
          (f := fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} => gaussianRho (G.s l) (G.emb w.val))
          hfull hinj
        exact lt_of_lt_of_le (gaussianRho_pos _ _) (hsc.le_tsum u fun _ _ => (gaussianRho_pos _ _).le)
      exact ENNReal.toReal_ofReal (div_nonneg (gaussianRho_pos _ _).le hRc_pos.le)
    dsimp only; rw [heq, one_mul]; exact ⟨le_rfl, le_rfl⟩

/-- Lift `idealSample_hi_eval` at `lvl = 3` to `fullArenaPMF S`, preserving `S.qs2, S.os1`! -/
theorem idealSample3_full_eval (cBad : ℝ≥0∞) (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞) (B : ℝ≥0∞)
    (hB : ∀ (S_hi' : HiSkel cfg), G.hiSkelValid S_hi' →
      ∀ (p_out : PMF (Fin cfg.m → ℤ)), G.IsGoodLvlDist 2 (G.K 2) p_out →
        (∑' w, p_out w * ∑' ar', fullArenaPMF ⟨S_hi', S.qs2, S.os1⟩ ar' * Φ w ar') ≤
          B + cBad * G.hiBadRem S_hi' 3) :
    (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSample 3 ar r * (cBad * (r.badStore : ℝ≥0∞) + Φ r.w r.ar)) ≤
      B + cBad * (G.hiBadUnit 3 + G.hiBadRem S.hi 3) := by
  have hLf4 := G.hValid.hLf4
  classical
  let attach (f2 : Nat → List (Fin cfg.m → ℤ)) (a : TowerArenaState cfg.m) : TowerArenaState cfg.m :=
    ⟨fun l c => if l = 1 then S.os1 c else if 3 ≤ l then a.oneSlot l c else none,
     fun l c => if l = 2 then f2 c else []⟩
  have hatt_sample : ∀ (f2 : Nat → List (Fin cfg.m → ℤ)) (lvl : ℕ) (hl3 : 3 ≤ lvl) (ar : TowerArenaState cfg.m),
      G.idealSample lvl (attach f2 ar) =
        (G.idealSample lvl ar).map fun r => ⟨r.w, attach f2 r.ar, r.uf2, r.badStore, r.nCalls⟩ := by
    intro f2 lvl hl3 ar
    induction hpair : (cfg.L_f + 1 - lvl, 2 ^ (cfg.desc lvl).a - ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a))
      using WellFounded.induction (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
      generalizing lvl ar with
    | h pair ih =>
      by_cases htop : cfg.L_f < lvl
      · conv_lhs => unfold idealSample
        conv_rhs => unfold idealSample
        rw [dite_eq_left htop, dite_eq_left htop, PMF.map_comp]; rfl
      · conv_lhs => unfold idealSample
        conv_rhs => unfold idealSample
        simp only [htop, hl3, ↓reduceDIte, PMF.map_bind]
        have h1 := ih (cfg.L_f + 1 - (lvl + 1), 2 ^ (cfg.desc (lvl + 1)).a - ar.oneSlotOcc (lvl + 1) (2 ^ (cfg.desc (lvl + 1)).a))
          (by rw [← hpair]; exact Prod.Lex.left _ _ (show cfg.L_f + 1 - (lvl + 1) < cfg.L_f + 1 - lvl by omega))
          (lvl + 1) (by omega) ar rfl
        rw [h1, pmf_map_eq_bind, PMF.bind_bind]
        refine congrArg (PMF.bind (G.idealSample (lvl + 1) ar)) (funext fun r1 => ?_)
        rw [PMF.pure_bind]
        have hos_eq : (attach f2 r1.ar).oneSlot lvl (towerCoset cfg lvl r1.w) = r1.ar.oneSlot lvl (towerCoset cfg lvl r1.w) := by
          dsimp only [attach]; simp only [show lvl ≠ 1 by omega, hl3, ↓reduceIte]
        have hset_att : ∀ v, (attach f2 r1.ar).setOneSlot lvl (towerCoset cfg lvl r1.w) v =
            attach f2 (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) v) := fun v => by
          refine towerArena_ext (fun l c => ?_) (fun _ _ => rfl)
          unfold TowerArenaState.setOneSlot; dsimp only [attach]
          by_cases h1 : l = 1
          · subst h1; simp only [show (1 : ℕ) ≠ lvl by omega, false_and, ↓reduceIte]
          · by_cases h3 : 3 ≤ l
            · simp only [h1, h3, ↓reduceIte]
            · simp only [h1, h3, ↓reduceIte, show l ≠ lvl by omega, false_and]
        rw [hos_eq]
        cases hos : r1.ar.oneSlot lvl (towerCoset cfg lvl r1.w) with
        | some wOld => rw [PMF.pure_map, hset_att]
        | none =>
          have hocc_eq : ∀ a : TowerArenaState cfg.m, (attach f2 a).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) =
              a.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) := fun a => by
            unfold TowerArenaState.oneSlotOcc
            have h1 : ∀ c, (attach f2 a).oneSlot lvl c = a.oneSlot lvl c := fun c => by
              dsimp only [attach]; rw [ite_eq_right (show lvl ≠ 1 by omega), ite_eq_left hl3]
            exact congrArg Finset.card (Finset.filter_congr fun c _ => by rw [h1 c])
          dsimp only; rw [hset_att, hocc_eq, hocc_eq]
          by_cases hdec : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) <
              (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a)
          · simp only [hdec, ↓reduceDIte]
            have hle := oneSlotOcc_le (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)) lvl (2 ^ (cfg.desc lvl).a)
            have h2 := ih (cfg.L_f + 1 - lvl, 2 ^ (cfg.desc lvl).a -
                (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a))
              (by rw [← hpair]; exact Prod.Lex.right _ (show _ < _ by omega))
              lvl hl3 (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)) rfl
            rw [h2, PMF.map_comp, PMF.map_comp]; congr 1
          · simp only [hdec, ↓reduceDIte, PMF.pure_map]
  have hhi_att : ∀ (S_hi' : HiSkel cfg) (f2 : Nat → List (Fin cfg.m → ℤ)),
      hiArenaPMF S_hi' f2 S.os1 =
        (hiArenaPMF S_hi' (fun _ => []) (fun _ => none)).map (attach f2) := fun S_hi' f2 => by
    unfold hiArenaPMF
    have hgen : ∀ k ar,
        (buildHiArena S_hi' (fun _ => []) (fun _ => none) k ar).map (attach f2) =
        buildHiArena S_hi' f2 S.os1 k (attach f2 ar) := by
      intro k; induction k with
      | zero => intro ar; unfold buildHiArena; rw [PMF.pure_map]
      | succ k ihk =>
        intro ar; unfold buildHiArena; dsimp only
        split_ifs with hl
        · rw [PMF.map_bind]; refine congrArg (PMF.bind _) (funext fun tbl => ?_)
          rw [ihk]; congr 1
          refine towerArena_ext (fun l' c' => ?_) (fun _ _ => rfl)
          dsimp only [attach]
          by_cases h1 : l' = 1
          · subst h1; simp only [show (1 : ℕ) ≠ cfg.L_f - k by omega, ↓reduceIte]
          · by_cases h3 : 3 ≤ l'
            · simp only [h1, h3, ↓reduceIte]
            · simp only [h1, h3, ↓reduceIte, show l' ≠ cfg.L_f - k by omega]
        · exact ihk ar
    rw [hgen]; congr 1
    refine towerArena_ext (fun l' c' => ?_) (fun _ _ => rfl)
    dsimp only [attach]; split_ifs <;> rfl
  let pi2 := piPMF fun c : Fin (2 ^ (cfg.desc 2).a) => listPMF (S.qs2 c)
  let f2Of (f2 : Fin (2 ^ (cfg.desc 2).a) → List (Fin cfg.m → ℤ)) : Nat → List (Fin cfg.m → ℤ) :=
    fun c => if hc : c < 2 ^ (cfg.desc 2).a then f2 ⟨c, hc⟩ else []
  have hfull_eq : ∀ (S_hi' : HiSkel cfg) (g : TowerArenaState cfg.m → ℝ≥0∞),
      (∑' ar, fullArenaPMF ⟨S_hi', S.qs2, S.os1⟩ ar * g ar) =
      ∑' ar0, hiArenaPMF S_hi' (fun _ => []) (fun _ => none) ar0 *
        ∑' f2, pi2 f2 * g (attach (f2Of f2) ar0) := fun S_hi' g => by
    unfold fullArenaPMF; dsimp only
    have h1 : ∀ ar, (∑' f2, pi2 f2 * hiArenaPMF S_hi' (f2Of f2) S.os1 ar) * g ar =
        ∑' f2, pi2 f2 * (hiArenaPMF S_hi' (f2Of f2) S.os1 ar * g ar) := fun ar => by
      rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun f2 => mul_assoc _ _ _
    simp_rw [PMF.bind_apply]
    rw [tsum_congr h1, tsum_comm]
    have hstep : ∀ f2, (∑' ar, pi2 f2 * (hiArenaPMF S_hi' (f2Of f2) S.os1 ar * g ar)) =
        ∑' ar0, hiArenaPMF S_hi' (fun _ => []) (fun _ => none) ar0 *
          (pi2 f2 * g (attach (f2Of f2) ar0)) := fun f2 => by
      rw [hhi_att S_hi' (f2Of f2)]
      trans (∑' ar : TowerArenaState cfg.m, ∑' ar0 : TowerArenaState cfg.m,
        pi2 f2 * ((if ar = attach (f2Of f2) ar0 then hiArenaPMF S_hi' (fun _ => []) (fun _ => none) ar0 else 0) * g ar))
      · exact tsum_congr fun ar => by
          rw [PMF.map_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]; refine tsum_congr fun ar0 => ?_
      rw [tsum_eq_single (attach (f2Of f2) ar0) (fun a ha => by rw [ite_eq_right ha, zero_mul, mul_zero])]
      rw [ite_eq_left rfl]; ring
    rw [tsum_congr hstep, tsum_comm]
    exact tsum_congr fun ar0 => by rw [← ENNReal.tsum_mul_left]
  let Φ_avg : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun w ar0 =>
    ∑' f2, pi2 f2 * Φ w (attach (f2Of f2) ar0)
  have hlhs_eq : (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSample 3 ar r * (cBad * (r.badStore : ℝ≥0∞) + Φ r.w r.ar)) =
      ∑' ar0, hiArenaPMF S.hi (fun _ => []) (fun _ => none) ar0 *
        ∑' r, G.idealSample 3 ar0 r * (cBad * (r.badStore : ℝ≥0∞) + Φ_avg r.w r.ar) := by
    rw [hfull_eq S.hi]
    refine tsum_congr fun ar0 => congrArg (hiArenaPMF S.hi (fun _ => []) (fun _ => none) ar0 * ·) ?_
    have hinner : ∀ f2,
        (∑' r, G.idealSample 3 (attach (f2Of f2) ar0) r * (cBad * (r.badStore : ℝ≥0∞) + Φ r.w r.ar)) =
        ∑' r, G.idealSample 3 ar0 r * (cBad * (r.badStore : ℝ≥0∞) + Φ r.w (attach (f2Of f2) r.ar)) := fun f2 => by
      rw [hatt_sample (f2Of f2) 3 le_rfl ar0]
      trans (∑' r : IdealRes cfg.m, ∑' r0 : IdealRes cfg.m,
        (if r = ⟨r0.w, attach (f2Of f2) r0.ar, r0.uf2, r0.badStore, r0.nCalls⟩ then G.idealSample 3 ar0 r0 else 0) *
          (cBad * (r.badStore : ℝ≥0∞) + Φ r.w r.ar))
      · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      refine tsum_congr fun r0 => ?_
      rw [tsum_eq_single ⟨r0.w, attach (f2Of f2) r0.ar, r0.uf2, r0.badStore, r0.nCalls⟩
        (fun r' hr' => by rw [ite_eq_right hr', zero_mul])]
      rw [ite_eq_left rfl]
    have hinner_eq : (∑' f2, pi2 f2 * ∑' r, G.idealSample 3 (attach (f2Of f2) ar0) r *
          (cBad * (r.badStore : ℝ≥0∞) + Φ r.w r.ar)) =
        ∑' f2, ∑' r, pi2 f2 * (G.idealSample 3 ar0 r *
          (cBad * (r.badStore : ℝ≥0∞) + Φ r.w (attach (f2Of f2) r.ar))) :=
      tsum_congr fun f2 => by rw [hinner f2, ← ENNReal.tsum_mul_left]
    rw [hinner_eq, tsum_comm]; refine tsum_congr fun r => ?_
    have hterm : ∀ f2, pi2 f2 * (G.idealSample 3 ar0 r *
          (cBad * (r.badStore : ℝ≥0∞) + Φ r.w (attach (f2Of f2) r.ar))) =
        G.idealSample 3 ar0 r * (pi2 f2 * (cBad * (r.badStore : ℝ≥0∞))) +
        G.idealSample 3 ar0 r * (pi2 f2 * Φ r.w (attach (f2Of f2) r.ar)) := fun f2 => by ring
    rw [tsum_congr hterm, tsum_add]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [ENNReal.tsum_mul_left]
    dsimp only [Φ_avg]; ring
  rw [hlhs_eq]
  refine G.idealSample_hi_eval (fun _ => []) (fun _ => none) cBad 3 le_rfl (by omega) S.hi hS.1 Φ_avg B ?_
  intro S_hi' hS_hi' _ p_out hp_out
  have hrhs : (∑' w, p_out w * ∑' ar0, hiArenaPMF S_hi' (fun _ => []) (fun _ => none) ar0 * Φ_avg w ar0) =
      ∑' w, p_out w * ∑' ar', fullArenaPMF ⟨S_hi', S.qs2, S.os1⟩ ar' * Φ w ar' :=
    tsum_congr fun w => congrArg (p_out w * ·) (hfull_eq S_hi' (Φ w)).symm
  rw [hrhs]; exact hB S_hi' hS_hi' p_out hp_out

end GoodTowerData
end Submission.Tower
