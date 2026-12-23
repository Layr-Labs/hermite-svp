import Submission.Bkz.BkzW3DualPrep
import Submission.BkzMath.DualInsertMath

/-!
# Wave-3 Sorting-GCD Dual Insertion Execution (`blk38_dualInsert`, `6524..6956`)

Proves exact bit-for-bit RV64IM equivalence between `blk38_dualInsert` (`IDX_W3_DUAL_INSERT = 6524`)
and `DualInsertMath.dualInsert B pos stop zBest`:
1. **`blk38_neg_loop_at`** (`6524..6614`): reverses `y[u] = bkzBestZ[s - 1 - u]`, negates row
   `pos + u` in-place via `w3_negate_base_cell_at` when `y[u] < 0`, and writes `|y[u]|` into
   `w3DualY[u]`, matching `negateNegRowsAux` and `zAbs (revCoord zBest)` bit-for-bit.
2. **`blk38_findTop2_at`** (`6614..6687`): scans `w3DualY[0..s-1]` and stores `(i, j) =
   DualInsertMath.findTop2 hs curY` into `SLOT_W3_I` (`62`) and `SLOT_W3_J` (`63`).
3. **`blk38_while_loop_at`** (`6614..6846`): Sorting-GCD Euclidean loop tracking `DualEntryInv`
   (bounding every intermediate basis entry by `(2 * Z) * R < 2^(32 * 19)`, so every row entry
   fits inside `Kind.basis.capacity = 19` limbs!), matching `DualInsertMath.dualInsertLoop`
   bit-for-bit and terminating in `≤ bitPot curY0 ≤ s * (B + 1)` iterations.
4. **`blk38_swap_last_at`** (`6846..6956`): swaps the unique nonzero row `pos + i` into slot
   `pos + s - 1 = stop - 1` (if `i ≠ s - 1`) and jumps to `IDX_W3_AFTER_INSERT`.
5. **`blk38_dualInsert_at`**: master composition theorem matching `DualInsertMath.dualInsert`
   bit-for-bit and preserving all non-basis non-wide base cells, all `w3Cells`, all `w3Persist`
   words, `PersistEq`, `SlotsBelowEq heap 54`, `x29`, and `x30`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.W3DualInsert

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState HermiteSVP.Bkz.EnumWeights
open HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros HermiteSVP.Bkz.W3DualPrep
open HermiteSVP.Bkz HermiteSVP.Bkz.DualInsert

/-! ## Section 1: Pure Entry-Bound Invariant, `findTop2` Fold, & BitVec Helpers -/

def HasBasisMat (k : Nat) (B : Hex.Matrix Int k k) (cells : AnyCell → Int) : Prop :=
  ∀ r c : Fin k, cells (.base ⟨.basis, 1024 * r.val + c.val⟩) = (B.row r)[c]

def BaseNonBasisWideEq (cells cells' : AnyCell → Int) : Prop :=
  ∀ c : Cell, c.kind ≠ .basis → c.kind ≠ .wide → cells' (.base c) = cells (.base c)

theorem BaseNonBasisWideEq.refl (cells : AnyCell → Int) : BaseNonBasisWideEq cells cells :=
  fun _ _ _ => rfl

theorem BaseNonBasisWideEq.trans {c1 c2 c3 : AnyCell → Int}
    (h12 : BaseNonBasisWideEq c1 c2) (h23 : BaseNonBasisWideEq c2 c3) :
    BaseNonBasisWideEq c1 c3 :=
  fun c hnb hnw => (h23 c hnb hnw).trans (h12 c hnb hnw)

/-- Lightweight entry-bound invariant tracked through `blk38_while_loop_at`:
every row `pos + u` (`u : Fin s`) is an integer combination `∑ t, T u t * B0.row (pos + t)` with
`∑ t, |T u t| ≤ M u ≤ max 1 Bcap`, preserving the `2 * Z` conservation law at every step! -/
structure DualEntryInvData {k s : Nat} (pos : Nat) (hstop : pos + s ≤ k)
    (B0 : Hex.Matrix Int k k) (Z Bcap : Nat)
    (Bcur : Hex.Matrix Int k k) (curY : Fin s → Nat) : Type where
  T : Fin s → Fin s → Int
  M : Fin s → Nat
  hrep : ∀ u : Fin s, ∀ col : Fin k,
    (Bcur.row ⟨pos + u.val, by omega⟩)[col] =
      ∑ t : Fin s, T u t * (B0.row ⟨pos + t.val, by omega⟩)[col]
  hl1 : ∀ u : Fin s, (∑ t : Fin s, (T u t).natAbs) ≤ M u
  hpair : ∀ r t : Fin s, r ≠ t → M r * curY t + M t * curY r ≤ Bcap
  hM_le : ∀ u : Fin s, M u ≤ max 1 Bcap
  hY_le : ∀ u : Fin s, curY u ≤ Z
  hnz : ∃ u : Fin s, 0 < curY u

def DualEntryInv {k s : Nat} (pos : Nat) (hstop : pos + s ≤ k)
    (B0 : Hex.Matrix Int k k) (Z Bcap : Nat)
    (Bcur : Hex.Matrix Int k k) (curY : Fin s → Nat) : Prop :=
  Nonempty (DualEntryInvData pos hstop B0 Z Bcap Bcur curY)

theorem DualEntryInv.hY_le {k s : Nat} {pos : Nat} {hstop : pos + s ≤ k}
    {B0 Bcur : Hex.Matrix Int k k} {Z Bcap : Nat} {curY : Fin s → Nat}
    (h : DualEntryInv pos hstop B0 Z Bcap Bcur curY) : ∀ u : Fin s, curY u ≤ Z :=
  h.elim fun d => d.hY_le

theorem DualEntryInv.hnz {k s : Nat} {pos : Nat} {hstop : pos + s ≤ k}
    {B0 Bcur : Hex.Matrix Int k k} {Z Bcap : Nat} {curY : Fin s → Nat}
    (h : DualEntryInv pos hstop B0 Z Bcap Bcur curY) : ∃ u : Fin s, 0 < curY u :=
  h.elim fun d => d.hnz

theorem DualEntryInv.init {k s : Nat} (pos : Nat) (hstop : pos + s ≤ k)
    (B0 : Hex.Matrix Int k k) (curY0 : Fin s → Nat) (Z : Nat)
    (hY : ∀ u : Fin s, curY0 u ≤ Z) (hnz : ∃ u : Fin s, 0 < curY0 u) :
    DualEntryInv pos hstop B0 Z (2 * Z) B0 curY0 := ⟨{
  T := fun u t => if u = t then 1 else 0
  M := fun _ => 1
  hrep := fun u col => by
    rw [Finset.sum_eq_single u]
    · simp
    · intro t _ htu; simp [Ne.symm htu]
    · intro h; exact False.elim (h (Finset.mem_univ u))
  hl1 := fun u => by
    rw [Finset.sum_eq_single u]
    · simp
    · intro t _ htu; simp [Ne.symm htu]
    · intro h; exact False.elim (h (Finset.mem_univ u))
  hpair := fun r t _ => by have hr := hY r; have ht := hY t; omega
  hM_le := fun _ => le_max_left 1 (2 * Z)
  hY_le := hY
  hnz := hnz
}⟩

theorem DualEntryInv.step {k s : Nat} {pos : Nat} {hs : 2 ≤ s} {hstop : pos + s ≤ k}
    {B0 Bcur : Hex.Matrix Int k k} {Z Bcap : Nat} {curY : Fin s → Nat}
    (hinv0 : DualEntryInv pos hstop B0 Z Bcap Bcur curY)
    (hj0 : curY (findTop2 hs curY).2 ≠ 0) :
    let res := dualInsertStep pos hs hstop Bcur curY
    DualEntryInv pos hstop B0 Z Bcap res.1 res.2 := by
  rcases hinv0 with ⟨hinv⟩
  intro res
  set p := findTop2 hs curY
  have ⟨hij, hle, htop2⟩ := findTop2_spec hs curY
  change p.1 ≠ p.2 at hij
  change curY p.2 ≤ curY p.1 at hle
  change ∀ u : Fin s, u ≠ p.1 → u ≠ p.2 → curY u ≤ curY p.2 at htop2
  have hj_pos : 0 < curY p.2 := Nat.pos_of_ne_zero hj0
  let q : Nat := curY p.1 / curY p.2
  let curY' : Fin s → Nat := Function.update curY p.1 (curY p.1 % curY p.2)
  let Bcur' : Hex.Matrix Int k k :=
    Hex.Matrix.rowAdd Bcur ⟨pos + p.2.val, by omega⟩ ⟨pos + p.1.val, by omega⟩ (-(q : Int))
  have hres : res = (Bcur', curY') := by
    dsimp only [res, dualInsertStep]
    change (if curY p.2 = 0 then (Bcur, curY) else (Bcur', curY')) = (Bcur', curY')
    rw [ite_eq_right hj0]
  rw [hres]
  let T' : Fin s → Fin s → Int :=
    Function.update hinv.T p.1 (fun t => hinv.T p.1 t - (q : Int) * hinv.T p.2 t)
  let M' : Fin s → Nat := Function.update hinv.M p.1 (hinv.M p.1 + q * hinv.M p.2)
  have hpair' : ∀ r t : Fin s, r ≠ t → M' r * curY' t + M' t * curY' r ≤ Bcap :=
    sortingGcd_pair_inv hinv.hpair hij hj_pos hle htop2
  refine ⟨⟨T', M', ?_, ?_, hpair', ?_, ?_, ?_⟩⟩
  · intro u col
    by_cases hu : u = p.1
    · subst hu
      have hrow : (Bcur'.row ⟨pos + p.1.val, by omega⟩)[col] =
          (Bcur.row ⟨pos + p.1.val, by omega⟩)[col] + (-(q : Int)) * (Bcur.row ⟨pos + p.2.val, by omega⟩)[col] := by
        rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
        dsimp only [Bcur']
        rw [Hex.Matrix.getElem_rowAdd, ite_eq_left rfl]
      rw [hrow, hinv.hrep p.1 col, hinv.hrep p.2 col]
      simp only [T', Function.update_self]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    · have hne_row : (⟨pos + u.val, by omega⟩ : Fin k) ≠ ⟨pos + p.1.val, by omega⟩ :=
        fun h => hu (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      have hrow : (Bcur'.row ⟨pos + u.val, by omega⟩)[col] = (Bcur.row ⟨pos + u.val, by omega⟩)[col] := by
        rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
        dsimp only [Bcur']
        rw [Hex.Matrix.getElem_rowAdd, ite_eq_right hne_row]
      rw [hrow, hinv.hrep u col]
      simp only [T', Function.update_of_ne hu]
  · intro u
    by_cases hu : u = p.1
    · subst hu
      simp only [T', M', Function.update_self]
      calc (∑ t : Fin s, (hinv.T p.1 t - (q : Int) * hinv.T p.2 t).natAbs)
          ≤ ∑ t : Fin s, ((hinv.T p.1 t).natAbs + q * (hinv.T p.2 t).natAbs) :=
            Finset.sum_le_sum fun t _ => by
              have h1 := Int.natAbs_sub_le (hinv.T p.1 t) ((q : Int) * hinv.T p.2 t)
              rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
        _ = (∑ t : Fin s, (hinv.T p.1 t).natAbs) + q * (∑ t : Fin s, (hinv.T p.2 t).natAbs) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ hinv.M p.1 + q * hinv.M p.2 :=
            Nat.add_le_add (hinv.hl1 p.1) (Nat.mul_le_mul_left q (hinv.hl1 p.2))
    · simp only [T', M', Function.update_of_ne hu]; exact hinv.hl1 u
  · intro u
    by_cases hu : u = p.1
    · subst hu
      have h1 := hpair' p.1 p.2 hij
      have hcj : curY' p.2 = curY p.2 := by simp [curY', Function.update_of_ne hij.symm]
      rw [hcj] at h1
      have hleB : M' p.1 ≤ Bcap := by
        calc M' p.1 = M' p.1 * 1 := (Nat.mul_one _).symm
          _ ≤ M' p.1 * curY p.2 := Nat.mul_le_mul_left _ hj_pos
          _ ≤ M' p.1 * curY p.2 + M' p.2 * curY' p.1 := Nat.le_add_right _ _
          _ ≤ Bcap := h1
      exact hleB.trans (le_max_right 1 Bcap)
    · simp only [M', Function.update_of_ne hu]; exact hinv.hM_le u
  · intro u
    by_cases hu : u = p.1
    · subst hu
      simp only [curY', Function.update_self]
      exact le_trans (Nat.mod_le _ _) (hinv.hY_le p.1)
    · simp only [curY', Function.update_of_ne hu]; exact hinv.hY_le u
  · exact ⟨p.2, by simp [curY', Function.update_of_ne hij.symm, hj_pos]⟩

theorem DualEntryInv.entry_natAbs_lt {k s : Nat} {pos : Nat} {hstop : pos + s ≤ k}
    {B0 Bcur : Hex.Matrix Int k k} {Z Bcap R : Nat} {curY : Fin s → Nat}
    (hinv0 : DualEntryInv pos hstop B0 Z Bcap Bcur curY)
    (hB0 : ∀ r c : Fin k, ((B0.row r)[c]).natAbs < R)
    (hcap : max 1 Bcap * R ≤ 2 ^ (32 * 19)) (hRpos : 0 < R) :
    ∀ u : Fin s, ∀ col : Fin k, ((Bcur.row ⟨pos + u.val, by omega⟩)[col]).natAbs < 2 ^ (32 * 19) := by
  rcases hinv0 with ⟨hinv⟩
  intro u col
  rw [hinv.hrep u col]
  have h1 : (∑ t : Fin s, hinv.T u t * (B0.row ⟨pos + t.val, by omega⟩)[col]).natAbs ≤
      ∑ t : Fin s, (hinv.T u t).natAbs * ((B0.row ⟨pos + t.val, by omega⟩)[col]).natAbs := by
    calc (∑ t : Fin s, hinv.T u t * (B0.row ⟨pos + t.val, by omega⟩)[col]).natAbs
        ≤ ∑ t : Fin s, (hinv.T u t * (B0.row ⟨pos + t.val, by omega⟩)[col]).natAbs := by
          have habs := Finset.abs_sum_le_sum_abs
            (f := fun t : Fin s => hinv.T u t * (B0.row ⟨pos + t.val, by omega⟩)[col]) Finset.univ
          simp only [Int.abs_eq_natAbs, ← Nat.cast_sum] at habs
          exact_mod_cast habs
      _ = ∑ t : Fin s, (hinv.T u t).natAbs * ((B0.row ⟨pos + t.val, by omega⟩)[col]).natAbs :=
          Finset.sum_congr rfl fun t _ => Int.natAbs_mul _ _
  have h2 : ∑ t : Fin s, (hinv.T u t).natAbs * ((B0.row ⟨pos + t.val, by omega⟩)[col]).natAbs ≤
      ∑ t : Fin s, (hinv.T u t).natAbs * (R - 1) :=
    Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _ (by have := hB0 ⟨pos + t.val, by omega⟩ col; omega)
  rw [← Finset.sum_mul] at h2
  have h3 : (∑ t : Fin s, (hinv.T u t).natAbs) * (R - 1) ≤ max 1 Bcap * (R - 1) :=
    Nat.mul_le_mul_right _ ((hinv.hl1 u).trans (hinv.hM_le u))
  have h4 : max 1 Bcap * (R - 1) < max 1 Bcap * R := by
    have hMpos : 0 < max 1 Bcap := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 Bcap)
    exact Nat.mul_lt_mul_of_pos_left (by omega) hMpos
  omega

theorem bitPot_step_lt {s : Nat} (hs : 2 ≤ s) (curY : Fin s → Nat)
    (hj0 : curY (findTop2 hs curY).2 ≠ 0) :
    let p := findTop2 hs curY
    bitPot (Function.update curY p.1 (curY p.1 % curY p.2)) < bitPot curY := by
  intro p
  have ⟨_, hle, _⟩ := findTop2_spec hs curY
  change curY p.2 ≤ curY p.1 at hle
  have hj_pos : 0 < curY p.2 := Nat.pos_of_ne_zero hj0
  have hlt := bitlen_mod_lt hj_pos hle
  have hp1_nz : curY p.1 ≠ 0 := by omega
  unfold bitPot
  apply Finset.sum_lt_sum
  · intro u _
    by_cases hu : u = p.1
    · subst hu; simp only [Function.update_self]; rw [ite_eq_right hp1_nz]; exact le_of_lt (by simpa [p] using hlt)
    · simp only [Function.update_of_ne hu]; exact le_rfl
  · exact ⟨p.1, Finset.mem_univ _, by simp only [Function.update_self]; rw [ite_eq_right hp1_nz]; simpa [p] using hlt⟩

/-- Matches `blk38`'s explicit `k = 2 .. s - 1` scan to `DualInsertMath.findTop2`. -/
def findTop2Step {s : Nat} (y : Fin s → Nat) (p : Fin s × Fin s) (k : Fin s) : Fin s × Fin s :=
  if y p.1 < y k then (k, p.1)
  else if y p.2 < y k then (p.1, k)
  else p

theorem findTop2_eq_fold_from_two {s : Nat} (hs : 2 ≤ s) (y : Fin s → Nat) :
    let i0 : Fin s := ⟨0, by omega⟩
    let i1 : Fin s := ⟨1, by omega⟩
    let init : Fin s × Fin s := if y i1 ≤ y i0 then (i0, i1) else (i1, i0)
    findTop2 hs y = ((List.finRange s).drop 2).foldl (findTop2Step y) init := by
  intro i0 i1 init
  unfold findTop2
  let f : Fin s × Fin s → Fin s → Fin s × Fin s := fun p k =>
    if k = p.1 ∨ k = p.2 then p
    else if y p.1 < y k then (k, p.1)
    else if y p.2 < y k then (p.1, k)
    else p
  have hrange : List.finRange s = i0 :: i1 :: (List.finRange s).drop 2 := by
    have hlen : 2 ≤ (List.finRange s).length := by simp [hs]
    have h0 : (List.finRange s)[0]'(by omega) = i0 := by simp [i0]
    have h1 : (List.finRange s)[1]'(by omega) = i1 := by simp [i1]
    rcases hcons0 : List.finRange s with _ | ⟨a, rest⟩
    · simp [hcons0] at hlen
    · rcases hcons1 : rest with _ | ⟨b, tl⟩
      · simp [hcons0, hcons1] at hlen
      · have ha : a = i0 := by simpa [hcons0] using h0
        have hb : b = i1 := by simpa [hcons0, hcons1] using h1
        subst ha hb; simp [hcons0, hcons1]
  rw [hrange]
  simp only [List.foldl_cons]
  have hf0 : f init i0 = init := by
    dsimp only [f, init]; split_ifs <;> simp_all
  have hf1 : f init i1 = init := by
    dsimp only [f, init]; split_ifs <;> simp_all
  change ((List.finRange s).drop 2).foldl f (f (f init i0) i1) = _
  rw [hf0, hf1]
  -- On `drop 2`, every element `k` has `2 ≤ k.val`, and our invariant `p.1.val < k.val ∧ p.2.val < k.val`
  -- ensures `k ≠ p.1 ∧ k ≠ p.2`, so `f p k = findTop2Step y p k`!
  have hfold : ∀ (m : Nat) (hm : 2 ≤ m) (hms : m ≤ s) (p : Fin s × Fin s),
      p.1.val < m → p.2.val < m →
      ((List.finRange s).drop m).foldl f p = ((List.finRange s).drop m).foldl (findTop2Step y) p := by
    intro m
    suffices ∀ (d : Nat) (m : Nat), m + d = s → 2 ≤ m → ∀ (p : Fin s × Fin s),
        p.1.val < m → p.2.val < m →
        ((List.finRange s).drop m).foldl f p = ((List.finRange s).drop m).foldl (findTop2Step y) p from
      fun hm hms p hp1 hp2 => this (s - m) m (by omega) hm p hp1 hp2
    intro d
    induction d with
    | zero =>
      intro m hms _ p _ _
      have hge : (List.finRange s).length ≤ m := by simp; omega
      rw [List.drop_eq_nil_of_le hge]; rfl
    | succ d ih =>
      intro m hms hm p hp1 hp2
      have hm_lt : m < (List.finRange s).length := by simp; omega
      rw [List.drop_eq_getElem_cons hm_lt]
      simp only [List.foldl_cons, List.getElem_finRange]
      let km : Fin s := ⟨m, by omega⟩
      have hne1 : km ≠ p.1 := fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega
      have hne2 : km ≠ p.2 := fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega
      have hstep_eq : f p km = findTop2Step y p km := by
        dsimp only [f, findTop2Step]
        rw [ite_eq_right (by intro h; rcases h with h | h; exact hne1 h; exact hne2 h)]
      have hcast_km : Fin.cast (List.length_finRange (n := s)) ⟨m, hm_lt⟩ = km := Fin.ext rfl
      rw [hcast_km, hstep_eq]
      have hlt1 : (findTop2Step y p km).1.val < m + 1 := by
        dsimp only [findTop2Step]; split_ifs <;> (try dsimp [km]) <;> omega
      have hlt2 : (findTop2Step y p km).2.val < m + 1 := by
        dsimp only [findTop2Step]; split_ifs <;> (try dsimp [km]) <;> omega
      exact ih (m + 1) (by omega) (by omega) (findTop2Step y p km) hlt1 hlt2
  exact hfold 2 le_rfl hs init (by dsimp only [init]; split_ifs <;> simp [i0, i1] <;> omega)
    (by dsimp only [init]; split_ifs <;> simp [i0, i1] <;> omega)

theorem basis_placed_of_lt {r c : Nat} (hr : r < 1024) (hc : c < 1024) :
    (Cell.mk .basis (1024 * r + c)).placed := by
  change 1024 * r + c < 1048576; omega

theorem w3DualY_placed {cfg : BkzConfig} {u : Nat} (hu : u < dualNuDim cfg) :
    (W3Word.mk .w3DualY u).placed cfg := by
  change u < cfg.beta
  exact lt_of_lt_of_le hu (Nat.min_le_left _ _)

theorem w3DualY_base_lt {cfg : BkzConfig} (hcfg : cfg.valid) :
    W3WordKind.w3DualY.base cfg < 2 ^ 44 := by
  have he := (W3Word.extent cfg ⟨.w3DualY, 0⟩ (by change 0 < cfg.beta; exact hcfg.2.2.1)).2
  have hr := (W3Region.extent cfg .w3DualY).2
  have hlt := w3TotalScratchBytes_lt_44 hcfg
  change W3WordKind.w3DualY.base cfg + 8 * 0 + 8 ≤ W3Region.limit cfg .w3DualY at he
  omega

theorem bkzBestZ_base_lt {cfg : BkzConfig} (hcfg : cfg.valid) :
    BkzWordKind.bkzBestZ.base cfg < 2 ^ 44 := by
  have he := (BkzWord.bounds cfg ⟨.bkzBestZ, 0⟩ (by change 0 < cfg.beta; exact hcfg.2.2.1)).2
  have hle := totalScratchBytes_le_w3Total cfg
  have hlt := w3TotalScratchBytes_lt_44 hcfg
  change BkzWordKind.bkzBestZ.base cfg + 8 * 0 + 8 ≤ totalScratchBytes cfg at he
  omega

theorem bkzScalarTmp_addr_lt {cfg : BkzConfig} (hcfg : cfg.valid) :
    BkzWordKind.bkzScalarTmp.base cfg + 8 * 0 < 2 ^ 44 := by
  have he := (BkzWord.bounds cfg ⟨.bkzScalarTmp, 0⟩ (by change 0 < 2; omega)).2
  have hle := totalScratchBytes_le_w3Total cfg
  have hlt := w3TotalScratchBytes_lt_44 hcfg
  change BkzWordKind.bkzScalarTmp.base cfg + 8 * 0 + 8 ≤ totalScratchBytes cfg at he
  omega

theorem ex_w3_load_bkzWord {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (rd baseReg : Reg) (hrd : rd ≠ .x0)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.LD rd baseReg 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (w : BkzWord) (hwp : w.placed cfg) (hptr : s.getReg baseReg = w.address cfg heap) :
    ∃ t, Cps (bkzImage cfg) regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = words w ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have haddr : s.getReg baseReg + signExtend12 (0 : BitVec 12) = w.address cfg heap := by
    rw [hptr, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
  have hcps := load_step_at (whole := bkzImage cfg) (regions := regions) hb rd baseReg 0 hcode s hpc
    (by rw [haddr]; exact acc.toBkz.bkzWord w hwp)
  refine ⟨execInstrBr s (.LD rd baseReg 0), hcps, ?_, (by simp only [execInstrBr, setPC_mem, setReg_mem]), ?_, ?_⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd,
      haddr, realizes.bkz.wordVal w hwp]
  · intro r hne
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]

private theorem bv64_add_neg1 {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (signExtend12 (-1 : BitVec 12)).toNat = 2 ^ 64 - 1 from rfl]
  omega

private theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem srli63_ofInt_eq_zero_iff {x : Int} (hlo : -(2 : Int) ^ 63 < x) (hhi : x < (2 : Int) ^ 63) :
    (BitVec.ofInt 64 x >>> (63#6 : BitVec 6).toNat = 0#64) ↔ 0 ≤ x := by
  have hsh : (63#6 : BitVec 6).toNat = 63 := rfl
  rw [hsh]
  have htoNat : (BitVec.ofInt 64 x).toNat = if 0 ≤ x then x.toNat else 2 ^ 64 - x.natAbs := by
    rw [BitVec.toNat_ofInt]
    have hpow : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by norm_num
    rw [hpow]
    split_ifs with h
    · have h1 : x % (2 ^ 64 : Int) = x := Int.emod_eq_of_lt h (by omega)
      rw [h1]
    · have h1 : x % (2 ^ 64 : Int) = 2 ^ 64 + x := by
        have h2 : (2 ^ 64 + x) % (2 ^ 64 : Int) = 2 ^ 64 + x :=
          Int.emod_eq_of_lt (by omega) (by omega)
        have h3 : (2 ^ 64 + x) % (2 ^ 64 : Int) = x % (2 ^ 64 : Int) := by
          rw [Int.add_emod, Int.emod_self, Int.zero_add, Int.emod_emod]
        rw [← h3, h2]
      rw [h1]; omega
  constructor
  · intro hz
    by_contra hlt
    have h1 : 2 ^ 63 ≤ (BitVec.ofInt 64 x).toNat := by
      rw [htoNat, ite_eq_right hlt]; omega
    have hdiv : 1 ≤ (BitVec.ofInt 64 x >>> 63).toNat := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    rw [hz] at hdiv; simp at hdiv
  · intro hnn
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, htoNat, ite_eq_left hnn]
    change x.toNat / 2 ^ 63 = 0
    exact Nat.div_eq_of_lt (by omega)

theorem neg_ofInt_eq_ofNat_natAbs {x : Int} (hneg : x < 0) (hlo : -(2 : Int) ^ 63 < x) :
    0#64 - BitVec.ofInt 64 x = BitVec.ofNat 64 x.natAbs := by
  rw [BitVec.zero_sub, ← BitVec.ofInt_neg]
  have hnn : 0 ≤ -x := by omega
  have hnat : (-x : Int) = (x.natAbs : Int) := by omega
  rw [hnat, BitVec.ofInt_natCast]

theorem ofInt_eq_ofNat_natAbs {x : Int} (hnn : 0 ≤ x) :
    BitVec.ofInt 64 x = BitVec.ofNat 64 x.natAbs := by
  have hnat : x = (x.natAbs : Int) := by omega
  conv_lhs => rw [hnat]
  rw [BitVec.ofInt_natCast]

/-! ## Section 2: `CodeSlice` Decomposition of `blk38_dualInsert` (`6524..6956`) -/

private structure Blk38Slices (cfg : BkzConfig) : Prop where
  d0  : CodeSlice (bkzImage cfg) 6524 [.SD .x29 .x0 432, .LD .x21 .x29 432, .LD .x22 .x29 408, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6528 IDX_W3_DI_NEG_EXIT), .LD .x21 .x29 408, .ADDI .x21 .x21 (-1), .LD .x22 .x29 432, .SUB .x21 .x21 .x22]
  d1  : CodeSlice (bkzImage cfg) 6533 (loadWordAddrReg .x18 .x21 (BkzWordKind.bkzBestZ.base cfg))
  d2  : CodeSlice (bkzImage cfg) 6543 [.LD .x23 .x18 0, .SRLI .x24 .x23 63#6, .BNE .x24 .x0 8, .JAL .x0 (jalOff 6546 IDX_W3_DI_STORE_POS), .SUB .x23 .x0 .x23]
  d3  : CodeSlice (bkzImage cfg) 6548 (loadWordAddrReg .x19 .x22 (W3WordKind.w3DualY.base cfg))
  d4  : CodeSlice (bkzImage cfg) 6558 [.SD .x19 .x23 0, .SD .x29 .x0 440, .LD .x21 .x29 440, .LD .x22 .x29 16, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6563 IDX_W3_DI_NCOL_EXIT), .LD .x21 .x29 392, .LD .x22 .x29 432, .ADD .x21 .x21 .x22, .LD .x23 .x29 440]
  d5  : CodeSlice (bkzImage cfg) 6568 (matrixIdx .x24 .x21 .x23)
  d6  : CodeSlice (bkzImage cfg) 6570 (loadCellPtrReg .x20 .x24 Kind.basis.base Kind.basis.stride)
  d7  : CodeSlice (bkzImage cfg) 6585 [.LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4, .BNE .x3 .x0 8, .JAL .x0 (jalOff 6590 IDX_W3_DI_NCOL_TAIL), .LD .x2 .x20 (-8), .XORI .x2 .x2 1, .SD .x20 .x2 (-8), .LD .x21 .x29 440, .ADDI .x21 .x21 1, .SD .x29 .x21 440, .JAL .x0 (jalOff 6597 IDX_W3_DI_NCOL_HEAD), .JAL .x0 (jalOff 6598 IDX_W3_DI_NEG_TAIL)]
  d8  : CodeSlice (bkzImage cfg) 6599 (loadWordAddrReg .x19 .x22 (W3WordKind.w3DualY.base cfg))
  d9  : CodeSlice (bkzImage cfg) 6609 [.SD .x19 .x23 0, .LD .x21 .x29 432, .ADDI .x21 .x21 1, .SD .x29 .x21 432, .JAL .x0 (jalOff 6613 IDX_W3_DI_NEG_HEAD)]
  d10 : CodeSlice (bkzImage cfg) 6614 (loadWordAddrConst .x18 (W3WordKind.w3DualY.base cfg) 0)
  d11 : CodeSlice (bkzImage cfg) 6622 [.LD .x21 .x18 0, .LD .x22 .x18 8, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6625 IDX_W3_DI_INIT_01), .ADDI .x23 .x0 1, .SD .x29 .x23 496, .SD .x29 .x0 504, .JAL .x0 (jalOff 6629 IDX_W3_DI_SCAN_INIT), .SD .x29 .x0 496, .ADDI .x23 .x0 1, .SD .x29 .x23 504, .ADDI .x21 .x0 2, .SD .x29 .x21 432, .LD .x21 .x29 432, .LD .x22 .x29 408, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6638 IDX_W3_DI_SCAN_EXIT), .LD .x21 .x29 432]
  d12 : CodeSlice (bkzImage cfg) 6640 (loadWordAddrReg .x18 .x21 (W3WordKind.w3DualY.base cfg))
  d13 : CodeSlice (bkzImage cfg) 6650 [.LD .x22 .x18 0, .LD .x23 .x29 496]
  d14 : CodeSlice (bkzImage cfg) 6652 (loadWordAddrReg .x19 .x23 (W3WordKind.w3DualY.base cfg))
  d15 : CodeSlice (bkzImage cfg) 6662 [.LD .x24 .x19 0, .BLTU .x24 .x22 8, .JAL .x0 (jalOff 6664 IDX_W3_DI_CHK_J), .SD .x29 .x23 504, .SD .x29 .x21 496, .JAL .x0 (jalOff 6667 IDX_W3_DI_SCAN_TAIL), .LD .x23 .x29 504]
  d16 : CodeSlice (bkzImage cfg) 6669 (loadWordAddrReg .x19 .x23 (W3WordKind.w3DualY.base cfg))
  d17 : CodeSlice (bkzImage cfg) 6679 [.LD .x24 .x19 0, .BLTU .x24 .x22 8, .JAL .x0 (jalOff 6681 IDX_W3_DI_SCAN_TAIL), .SD .x29 .x21 504, .LD .x21 .x29 432, .ADDI .x21 .x21 1, .SD .x29 .x21 432, .JAL .x0 (jalOff 6686 IDX_W3_DI_SCAN_HEAD), .LD .x22 .x29 504]
  d18 : CodeSlice (bkzImage cfg) 6688 (loadWordAddrReg .x19 .x22 (W3WordKind.w3DualY.base cfg))
  d19 : CodeSlice (bkzImage cfg) 6698 [.LD .x24 .x19 0, .BNE .x24 .x0 8, .JAL .x0 (jalOff 6700 IDX_W3_DI_SWAP_LAST), .LD .x21 .x29 496]
  d20 : CodeSlice (bkzImage cfg) 6702 (loadWordAddrReg .x18 .x21 (W3WordKind.w3DualY.base cfg))
  d21 : CodeSlice (bkzImage cfg) 6712 [.LD .x23 .x18 0, .DIVU .x25 .x23 .x24, .REMU .x26 .x23 .x24, .SD .x18 .x26 0]
  d22 : CodeSlice (bkzImage cfg) 6716 (loadWordAddrConst .x18 (BkzWordKind.bkzScalarTmp.base cfg) 0)
  d23 : CodeSlice (bkzImage cfg) 6724 [.SD .x18 .x25 0]
  d24 : CodeSlice (bkzImage cfg) 6725 (loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0)
  d25 : CodeSlice (bkzImage cfg) 6733 [.JAL .x1 (jalOff 6733 LEAF_INPUT_WORD), .SD .x29 .x0 440, .LD .x21 .x29 440, .LD .x22 .x29 16, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6738 IDX_W3_DI_AXPY_EXIT)]
  d26 : CodeSlice (bkzImage cfg) 6739 (loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0)
  d27 : CodeSlice (bkzImage cfg) 6747 [.LD .x21 .x29 392, .LD .x22 .x29 504, .ADD .x21 .x21 .x22, .LD .x23 .x29 440]
  d28 : CodeSlice (bkzImage cfg) 6751 (matrixIdx .x24 .x21 .x23)
  d29 : CodeSlice (bkzImage cfg) 6753 (loadCellPtrReg .x19 .x24 Kind.basis.base Kind.basis.stride)
  d30 : CodeSlice (bkzImage cfg) 6768 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  d31 : CodeSlice (bkzImage cfg) 6776 [.JAL .x1 (jalOff 6776 LEAF_MUL), .LD .x21 .x29 392, .LD .x22 .x29 496, .ADD .x21 .x21 .x22, .LD .x23 .x29 440]
  d32 : CodeSlice (bkzImage cfg) 6781 (matrixIdx .x24 .x21 .x23)
  d33 : CodeSlice (bkzImage cfg) 6783 [.SD .x29 .x24 464]
  d34 : CodeSlice (bkzImage cfg) 6784 (loadCellPtrReg .x18 .x24 Kind.basis.base Kind.basis.stride)
  d35 : CodeSlice (bkzImage cfg) 6799 (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0)
  d36 : CodeSlice (bkzImage cfg) 6807 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1)
  d37 : CodeSlice (bkzImage cfg) 6815 [.JAL .x1 (jalOff 6815 LEAF_SUB)]
  d38 : CodeSlice (bkzImage cfg) 6816 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1)
  d39 : CodeSlice (bkzImage cfg) 6824 [.LD .x24 .x29 464]
  d40 : CodeSlice (bkzImage cfg) 6825 (loadCellPtrReg .x20 .x24 Kind.basis.base Kind.basis.stride)
  d41 : CodeSlice (bkzImage cfg) 6840 [.JAL .x1 (jalOff 6840 LEAF_COPY), .LD .x21 .x29 440, .ADDI .x21 .x21 1, .SD .x29 .x21 440, .JAL .x0 (jalOff 6844 IDX_W3_DI_AXPY_HEAD), .JAL .x0 (jalOff 6845 IDX_W3_DI_WHILE), .LD .x21 .x29 496, .LD .x22 .x29 408, .ADDI .x22 .x22 (-1), .BNE .x21 .x22 8, .JAL .x0 (jalOff 6850 IDX_W3_DI_DONE), .SD .x29 .x22 504, .SD .x29 .x0 440, .LD .x21 .x29 440, .LD .x22 .x29 16, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6856 IDX_W3_DI_SWP_EXIT), .LD .x21 .x29 392, .LD .x22 .x29 496, .ADD .x21 .x21 .x22, .LD .x23 .x29 440]
  d42 : CodeSlice (bkzImage cfg) 6861 (matrixIdx .x24 .x21 .x23)
  d43 : CodeSlice (bkzImage cfg) 6863 [.SD .x29 .x24 464]
  d44 : CodeSlice (bkzImage cfg) 6864 (loadCellPtrReg .x18 .x24 Kind.basis.base Kind.basis.stride)
  d45 : CodeSlice (bkzImage cfg) 6879 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  d46 : CodeSlice (bkzImage cfg) 6887 [.JAL .x1 (jalOff 6887 LEAF_COPY), .LD .x21 .x29 392, .LD .x22 .x29 504, .ADD .x21 .x21 .x22, .LD .x23 .x29 440]
  d47 : CodeSlice (bkzImage cfg) 6892 (matrixIdx .x24 .x21 .x23)
  d48 : CodeSlice (bkzImage cfg) 6894 [.SD .x29 .x24 472]
  d49 : CodeSlice (bkzImage cfg) 6895 (loadCellPtrReg .x18 .x24 Kind.basis.base Kind.basis.stride)
  d50 : CodeSlice (bkzImage cfg) 6910 [.LD .x24 .x29 464]
  d51 : CodeSlice (bkzImage cfg) 6911 (loadCellPtrReg .x20 .x24 Kind.basis.base Kind.basis.stride)
  d52 : CodeSlice (bkzImage cfg) 6926 [.JAL .x1 (jalOff 6926 LEAF_COPY)]
  d53 : CodeSlice (bkzImage cfg) 6927 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0)
  d54 : CodeSlice (bkzImage cfg) 6935 [.LD .x24 .x29 472]
  d55 : CodeSlice (bkzImage cfg) 6936 (loadCellPtrReg .x20 .x24 Kind.basis.base Kind.basis.stride)
  d56 : CodeSlice (bkzImage cfg) 6951 [.JAL .x1 (jalOff 6951 LEAF_COPY), .LD .x21 .x29 440, .ADDI .x21 .x21 1, .SD .x29 .x21 440, .JAL .x0 (jalOff 6955 IDX_W3_DI_SWP_HEAD), .JAL .x0 (jalOff 6956 IDX_W3_AFTER_INSERT)]

private theorem blk38Slices (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) : Blk38Slices cfg := by
  have hb := (w3BlockSlices cfg hw3).b38
  unfold blk38_dualInsert at hb
  have ⟨d0, hb⟩  := hb.seq_cons_eq (next := 6533) (by unfold IDX_W3_DUAL_INSERT; rfl)
  have ⟨d1, hb⟩  := hb.seq_cons_eq (next := 6543) (by simp [loadWordAddrReg, loadConst7])
  have ⟨d2, hb⟩  := hb.seq_cons_eq (next := 6548) (by simp)
  have ⟨d3, hb⟩  := hb.seq_cons_eq (next := 6558) (by simp [loadWordAddrReg, loadConst7])
  have ⟨d4, hb⟩  := hb.seq_cons_eq (next := 6568) (by simp)
  have ⟨d5, hb⟩  := hb.seq_cons_eq (next := 6570) (by simp [matrixIdx])
  have ⟨d6, hb⟩  := hb.seq_cons_eq (next := 6585) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨d7, hb⟩  := hb.seq_cons_eq (next := 6599) (by simp)
  have ⟨d8, hb⟩  := hb.seq_cons_eq (next := 6609) (by simp [loadWordAddrReg, loadConst7])
  have ⟨d9, hb⟩  := hb.seq_cons_eq (next := 6614) (by simp)
  have ⟨d10, hb⟩ := hb.seq_cons_eq (next := 6622) (by simp [loadWordAddrConst, loadConst7])
  have ⟨d11, hb⟩ := hb.seq_cons_eq (next := 6640) (by simp)
  have ⟨d12, hb⟩ := hb.seq_cons_eq (next := 6650) (by simp [loadWordAddrReg, loadConst7])
  have ⟨d13, hb⟩ := hb.seq_cons_eq (next := 6652) (by simp)
  have ⟨d14, hb⟩ := hb.seq_cons_eq (next := 6662) (by simp [loadWordAddrReg, loadConst7])
  have ⟨d15, hb⟩ := hb.seq_cons_eq (next := 6669) (by simp)
  have ⟨d16, hb⟩ := hb.seq_cons_eq (next := 6679) (by simp [loadWordAddrReg, loadConst7])
  have ⟨d17, hb⟩ := hb.seq_cons_eq (next := 6688) (by simp)
  have ⟨d18, hb⟩ := hb.seq_cons_eq (next := 6698) (by simp [loadWordAddrReg, loadConst7])
  have ⟨d19, hb⟩ := hb.seq_cons_eq (next := 6702) (by simp)
  have ⟨d20, hb⟩ := hb.seq_cons_eq (next := 6712) (by simp [loadWordAddrReg, loadConst7])
  have ⟨d21, hb⟩ := hb.seq_cons_eq (next := 6716) (by simp)
  have ⟨d22, hb⟩ := hb.seq_cons_eq (next := 6724) (by simp [loadWordAddrConst, loadConst7])
  have ⟨d23, hb⟩ := hb.seq_cons_eq (next := 6725) (by simp)
  have ⟨d24, hb⟩ := hb.seq_cons_eq (next := 6733) (by simp [loadCellPtrConst, loadConst7])
  have ⟨d25, hb⟩ := hb.seq_cons_eq (next := 6739) (by simp)
  have ⟨d26, hb⟩ := hb.seq_cons_eq (next := 6747) (by simp [loadCellPtrConst, loadConst7])
  have ⟨d27, hb⟩ := hb.seq_cons_eq (next := 6751) (by simp)
  have ⟨d28, hb⟩ := hb.seq_cons_eq (next := 6753) (by simp [matrixIdx])
  have ⟨d29, hb⟩ := hb.seq_cons_eq (next := 6768) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨d30, hb⟩ := hb.seq_cons_eq (next := 6776) (by simp [loadCellPtrConst, loadConst7])
  have ⟨d31, hb⟩ := hb.seq_cons_eq (next := 6781) (by simp)
  have ⟨d32, hb⟩ := hb.seq_cons_eq (next := 6783) (by simp [matrixIdx])
  have ⟨d33, hb⟩ := hb.seq_cons_eq (next := 6784) (by simp)
  have ⟨d34, hb⟩ := hb.seq_cons_eq (next := 6799) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨d35, hb⟩ := hb.seq_cons_eq (next := 6807) (by simp [loadCellPtrConst, loadConst7])
  have ⟨d36, hb⟩ := hb.seq_cons_eq (next := 6815) (by simp [loadCellPtrConst, loadConst7])
  have ⟨d37, hb⟩ := hb.seq_cons_eq (next := 6816) (by simp)
  have ⟨d38, hb⟩ := hb.seq_cons_eq (next := 6824) (by simp [loadCellPtrConst, loadConst7])
  have ⟨d39, hb⟩ := hb.seq_cons_eq (next := 6825) (by simp)
  have ⟨d40, hb⟩ := hb.seq_cons_eq (next := 6840) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨d41, hb⟩ := hb.seq_cons_eq (next := 6861) (by simp)
  have ⟨d42, hb⟩ := hb.seq_cons_eq (next := 6863) (by simp [matrixIdx])
  have ⟨d43, hb⟩ := hb.seq_cons_eq (next := 6864) (by simp)
  have ⟨d44, hb⟩ := hb.seq_cons_eq (next := 6879) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨d45, hb⟩ := hb.seq_cons_eq (next := 6887) (by simp [loadCellPtrConst, loadConst7])
  have ⟨d46, hb⟩ := hb.seq_cons_eq (next := 6892) (by simp)
  have ⟨d47, hb⟩ := hb.seq_cons_eq (next := 6894) (by simp [matrixIdx])
  have ⟨d48, hb⟩ := hb.seq_cons_eq (next := 6895) (by simp)
  have ⟨d49, hb⟩ := hb.seq_cons_eq (next := 6910) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨d50, hb⟩ := hb.seq_cons_eq (next := 6911) (by simp)
  have ⟨d51, hb⟩ := hb.seq_cons_eq (next := 6926) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨d52, hb⟩ := hb.seq_cons_eq (next := 6927) (by simp)
  have ⟨d53, hb⟩ := hb.seq_cons_eq (next := 6935) (by simp [loadCellPtrConst, loadConst7])
  have ⟨d54, hb⟩ := hb.seq_cons_eq (next := 6936) (by simp)
  have ⟨d55, hb⟩ := hb.seq_cons_eq (next := 6951) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨d56, _⟩  := hb.seq_cons_eq (next := 6957) (by simp)
  exact ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
         d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36, d37,
         d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55, d56⟩

/-! ## Section 3: Sign-Normalization Loop (`blk38_neg_loop_at`) & Top-2 Scanner (`blk38_findTop2_at`) -/

private theorem blk38_neg_col_loop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos u : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hw3 : cfg.w3Mode = true) (hk : k ≤ 1024) (hpu : pos + u < k)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (B : Hex.Matrix Int k k) (hB : HasBasisMat k B cells)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_DI_NCOL_HEAD)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hK : s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hU : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hR0 : s0.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 0)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs bc cells',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ 45 * k + 6 ∧ bc ≤ 45 * k + 6 ∧
      t.pc = pcAt IDX_W3_DI_NEG_TAIL ∧
      W3Realizes cfg t heap live w3Live cells' w3Cells words w3Words ∧
      HasBasisMat k (Hex.Matrix.rowScale B ⟨pos + u, hpu⟩ (-1)) cells' ∧
      BaseNonBasisWideEq cells cells' ∧
      (∀ c : BkzCell, cells' (.bkz c) = cells (.bkz c)) ∧
      (∀ slot < 64, slot ≠ SLOT_R → t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk38Slices cfg hw3
  have hneg9 : CodeSlice (bkzImage cfg) 6585
      [.LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4,
       .BNE .x3 .x0 8, .JAL .x0 (jalOff (6585 + 5) (6585 + 9)),
       .LD .x2 .x20 (-8), .XORI .x2 .x2 1, .SD .x20 .x2 (-8)] :=
    codeSlice_sub_slice sl.d7 0 rfl (fun j hj => by
      have hj9 : j < 9 := hj
      interval_cases j <;> exact ⟨by decide, rfl⟩)
  have hLoop : ∀ (fuel col : Nat) (hfc : col + fuel = k) (curC : AnyCell → Int) (st : State),
      st.pc = pcAt IDX_W3_DI_NCOL_HEAD →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      st.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k →
      st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos →
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u →
      st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 col →
      W3Realizes cfg st heap live w3Live curC w3Cells words w3Words →
      (∀ r c : Fin k, curC (.base ⟨.basis, 1024 * r.val + c.val⟩) =
        if r.val = pos + u ∧ c.val < col then -(B.row r)[c] else (B.row r)[c]) →
      BaseNonBasisWideEq cells curC →
      (∀ c : BkzCell, curC (.bkz c) = cells (.bkz c)) →
      ∃ st' bs bc curC',
        Cps (bkzImage cfg) regions st st' bs bc ∧
        bs ≤ 45 * fuel + 4 ∧ bc ≤ 45 * fuel + 4 ∧
        st'.pc = pcAt IDX_W3_DI_NCOL_EXIT ∧
        W3Realizes cfg st' heap live w3Live curC' w3Cells words w3Words ∧
        HasBasisMat k (Hex.Matrix.rowScale B ⟨pos + u, hpu⟩ (-1)) curC' ∧
        BaseNonBasisWideEq cells curC' ∧
        (∀ c : BkzCell, curC' (.bkz c) = cells (.bkz c)) ∧
        (∀ slot < 64, slot ≠ SLOT_R → st'.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot)) ∧
        st'.getReg .x29 = BitVec.ofNat 64 heap ∧
        st'.getReg .x30 = st.getReg .x30 := by
    intro fuel
    induction fuel with
    | zero =>
      intro col hfc curC st hpc h29' hK' hP' hU' hR' hreal hmat hnbw hbkz
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.d4 2 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_K) (by omega) .x22 (by decide) (by unfold SLOT_K; decide)
        (codeSlice_at_eq sl.d4 3 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_NCOL_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.d4 4 (by decide) rfl) (codeSlice_at_eq sl.d4 5 (by decide) rfl) t2 pc2
      have hge : ¬ ((t2.getReg .x21).toNat < (t2.getReg .x22).toNat) := by
        rw [r2 .x21 (by decide), r1_21, hR', r2_22, getMem_of_mem_eq m1 _, hK',
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ite_eq_right hge] at pc3
      have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
      refine ⟨t3, _, _, curC, (c1.trans c2).trans c3, by omega, by omega, pc3, hreal.of_mem_eq hm03,
        ?_, hnbw, hbkz, fun slot _ _ => getMem_of_mem_eq hm03 _,
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29')),
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))⟩
      intro r c
      rw [hmat r c]
      simp only [Hex.Matrix.getElem_row]
      rw [Hex.Matrix.getElem_rowScale]
      by_cases hr : r = ⟨pos + u, hpu⟩
      · have hr' : r.val = pos + u := congrArg Fin.val hr
        have hc' : c.val < col := by have := c.isLt; omega
        rw [ite_eq_left ⟨hr', hc'⟩, ite_eq_left hr, ← hr]; ring
      · have hr' : ¬ (r.val = pos + u ∧ c.val < col) := fun h => hr (Fin.ext h.1)
        rw [ite_eq_right hr', ite_eq_right hr]
    | succ fuel ih =>
      intro col hfc curC st hpc h29' hK' hP' hU' hR' hreal hmat hnbw hbkz
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.d4 2 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_K) (by omega) .x22 (by decide) (by unfold SLOT_K; decide)
        (codeSlice_at_eq sl.d4 3 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_NCOL_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.d4 4 (by decide) rfl) (codeSlice_at_eq sl.d4 5 (by decide) rfl) t2 pc2
      have hlt : (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hR', r2_22, getMem_of_mem_eq m1 _, hK',
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ite_eq_left hlt] at pc3
      have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
      have h29_3 : t3.getReg .x29 = BitVec.ofNat 64 heap :=
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29'))
      have h30_3 : t3.getReg .x30 = st.getReg .x30 :=
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
      -- `6564..6584`: `x20 := basis[pos + u, col].pointer`
      obtain ⟨t4, c4, pc4, m4, r4_21, r4⟩ := ex_load_slot (slot := SLOT_POS) (by omega) .x21 (by decide) (by unfold SLOT_POS; decide)
        (codeSlice_at_eq sl.d4 6 (by decide) rfl) t3 pc3 h29_3 acc.toBkz
      obtain ⟨t5, c5, pc5, m5, r5_22, r5⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x22 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.d4 7 (by decide) rfl) t4 pc4 ((r4 .x29 (by decide)).trans h29_3) acc.toBkz
      obtain ⟨t6, c6, pc6, m6, r6_21, r6⟩ := ex_add (by omega) .x21 .x21 .x22 (by decide)
        (codeSlice_at_eq sl.d4 8 (by decide) rfl) t5 pc5
      have h6_21 : t6.getReg .x21 = BitVec.ofNat 64 (pos + u) := by
        rw [r6_21, r5 .x21 (by decide), r4_21, getMem_of_mem_eq hm03 _, hP',
            r5_22, getMem_of_mem_eq (m4.trans hm03) _, hU', ← BitVec.ofNat_add]
      obtain ⟨t7, c7, pc7, m7, r7_23, r7⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x23 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.d4 9 (by decide) rfl) t6 pc6
        ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h29_3))) acc.toBkz
      obtain ⟨t8, c8, pc8, m8, r8_24, r8⟩ := ex_matrixIdx (by omega) .x24 .x21 .x23 (by decide) (by decide)
        (by omega) sl.d5 t7 pc7 ((r7 .x21 (by decide)).trans h6_21)
        (r7_23.trans ((getMem_of_mem_eq (m6.trans (m5.trans (m4.trans hm03))) _).trans hR'))
      have h29_8 : t8.getReg .x29 = BitVec.ofNat 64 heap :=
        (r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans
          ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h29_3))))
      obtain ⟨t9, c9, pc9, m9, r9_20, r9⟩ := ex_loadCellPtrReg (by omega) .x20 .x24
        (by decide) (by decide) (by decide) (by decide) (by decide)
        Kind.basis.base Kind.basis.stride (by decide) (by decide) sl.d6 t8 pc8 h29_8 r8_24
      have hm09 : t9.mem = st.mem := m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans hm03)))))
      let bC : Cell := ⟨.basis, 1024 * (pos + u) + col⟩
      have hbP : bC.placed := basis_placed_of_lt (by omega) (by omega)
      -- `6585..6593`: `w3_negate_base_cell_at`
      obtain ⟨t10, cy10, c10, hcy10, pc10, hreal10, hctrl10, r10⟩ := w3_negate_base_cell_at (by omega) hneg9
        t9 pc9 (hreal.of_mem_eq hm09) acc bC hbP r9_20
      have h29_10 : t10.getReg .x29 = BitVec.ofNat 64 heap :=
        (r10 .x29 (by decide)).trans ((r9 .x29 (by decide) (by decide)).trans h29_8)
      have h30_10 : t10.getReg .x30 = st.getReg .x30 :=
        (r10 .x30 (by decide)).trans ((r9 .x30 (by decide) (by decide)).trans
          ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans
            ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h30_3))))))
      -- `6594..6597`: `SLOT_R := col + 1; JAL x0 NCOL_HEAD`
      obtain ⟨t11, c11, pc11, m11, r11_21, r11⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.d7 9 (by decide) rfl) t10 pc10 h29_10 acc.toBkz
      obtain ⟨t12, c12, pc12, m12, r12_21, r12⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
        (codeSlice_at_eq sl.d7 10 (by decide) rfl) t11 pc11
      have h12_21 : t12.getReg .x21 = BitVec.ofNat 64 (col + 1) := by
        rw [r12_21, r11_21, hctrl10 SLOT_R (by unfold SLOT_R; decide), getMem_of_mem_eq hm09 _, hR',
            show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      obtain ⟨t13, c13, pc13, hreal13, hR13, hsl13, r13⟩ := ex_w3_store_slot (slot := SLOT_R) (by omega) .x21
        (by unfold SLOT_R; decide) (codeSlice_at_eq sl.d7 11 (by decide) rfl)
        t12 pc12 ((r12 .x29 (by decide)).trans ((r11 .x29 (by decide)).trans h29_10))
        (hreal10.of_mem_eq (m12.trans m11)) acc
      obtain ⟨t14, c14, pc14, m14, r14⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DI_NCOL_HEAD; omega)
        (codeSlice_at_eq sl.d7 12 (by decide) rfl) t13 pc13
      have hsl_0_14 : ∀ slot < 64, slot ≠ SLOT_R → t14.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) :=
        fun slot hs hne => (getMem_of_mem_eq m14 _).trans ((hsl13 slot hs hne).trans
          ((getMem_of_mem_eq (m12.trans m11) _).trans ((hctrl10 slot hs).trans (getMem_of_mem_eq hm09 _))))
      let curC1 := updateMap curC (.base bC) (-(curC (.base bC)))
      have hmat1 : ∀ r c : Fin k, curC1 (.base ⟨.basis, 1024 * r.val + c.val⟩) =
          if r.val = pos + u ∧ c.val < col + 1 then -(B.row r)[c] else (B.row r)[c] := by
        intro r c
        by_cases hrc : r.val = pos + u ∧ c.val = col
        · have heq : (AnyCell.base ⟨.basis, 1024 * r.val + c.val⟩) = .base bC := by
            congr 1; dsimp [bC]; rw [hrc.1, hrc.2]
          rw [heq]; simp only [curC1, updateMap, ↓reduceIte]
          rw [← heq, hmat r c, ite_eq_right (by omega), ite_eq_left (by omega)]
        · have hne : (AnyCell.base ⟨.basis, 1024 * r.val + c.val⟩) ≠ .base bC := by
            intro h; injection h with h'; injection h' with _ hidx
            have hrLt : r.val < 1024 := by omega
            have hcLt : c.val < 1024 := by omega
            have := nu_idx_inj hcLt (by omega) hidx
            exact hrc this
          simp only [curC1, updateMap, hne, ↓reduceIte]
          rw [hmat r c]
          by_cases h1 : r.val = pos + u ∧ c.val < col
          · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
          · rw [ite_eq_right h1, ite_eq_right (by intro h2; exact h1 ⟨h2.1, by omega⟩)]
      obtain ⟨t15, bs15, bc15, curC2, c15, hbs15, hbc15, pc15, hreal15, hmat15, hnbw15, hbkz15, hsl15, h29_15, h30_15⟩ :=
        ih (col + 1) (by omega) curC1 t14 pc14
          ((r14 .x29).trans ((r13 .x29).trans ((r12 .x29 (by decide)).trans ((r11 .x29 (by decide)).trans h29_10))))
          ((hsl_0_14 SLOT_K (by unfold SLOT_K; decide) (by decide)).trans hK')
          ((hsl_0_14 SLOT_POS (by unfold SLOT_POS; decide) (by decide)).trans hP')
          ((hsl_0_14 SLOT_U (by unfold SLOT_U; decide) (by decide)).trans hU')
          ((getMem_of_mem_eq m14 _).trans (hR13.trans h12_21))
          (hreal13.of_mem_eq m14) hmat1
          (hnbw.trans fun c hnb _ => by
            have hne : AnyCell.base c ≠ AnyCell.base bC := fun h => hnb (congrArg Cell.kind (AnyCell.base.inj h))
            simp [curC1, updateMap, hne])
          (fun c => by
            have hne : AnyCell.bkz c ≠ AnyCell.base bC := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
            simp only [curC1, updateMap, hne, ↓reduceIte]; exact hbkz c)
      have hcps_step := (((((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans c12).trans c13).trans c14)
      refine ⟨t15, _, _, curC2, hcps_step.trans c15, by omega, by omega, pc15, hreal15, hmat15, hnbw15, hbkz15,
        fun slot hs hne => (hsl15 slot hs hne).trans (hsl_0_14 slot hs hne), h29_15,
        h30_15.trans ((r14 .x30).trans ((r13 .x30).trans ((r12 .x30 (by decide)).trans ((r11 .x30 (by decide)).trans h30_10))))⟩
  obtain ⟨st1, bs1, bc1, cells1, hc1, hbs1, hbc1, hpc1, hreal1, hmat1, hnbw1, hbkz1, hsl1, h29_1, h30_1⟩ :=
    hLoop k 0 (by omega) cells s0 hpc0 h29 hK hPos hU hR0 hreal0
      (fun r c => by rw [ite_eq_right (by omega)]; exact hB r c)
      (BaseNonBasisWideEq.refl cells) (fun _ => rfl)
  obtain ⟨st2, hc2, hpc2, hm2, hr2⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DI_NEG_TAIL; omega)
    (codeSlice_at_eq sl.d7 13 (by decide) rfl) st1 hpc1
  exact ⟨st2, _, _, cells1, hc1.trans hc2, by omega, by omega, hpc2, hreal1.of_mem_eq hm2, hmat1, hnbw1, hbkz1,
    fun slot hs hne => (getMem_of_mem_eq hm2 _).trans (hsl1 slot hs hne), (hr2 .x29).trans h29_1, (hr2 .x30).trans h30_1⟩

/-- Phase 1 (`6524..6614`) of `blk38_dualInsert`:
populates `w3DualY[u] := |revCoord z u|` and negates every row `pos + u` where `revCoord z u < 0`,
matching `negateNegRowsAux pos hstop (revCoord z) s le_rfl B` and `zAbs (revCoord z)` bit-for-bit! -/
private theorem blk38_neg_loop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k) (hk : k ≤ 1024)
    (hsB : stop - pos ≤ cfg.beta) (hsD : stop - pos ≤ dualNuDim cfg)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (B : Hex.Matrix Int k k) (hB : HasBasisMat k B cells)
    (z : Fin (stop - pos) → Int)
    (hBestZ : ∀ u : Fin (stop - pos), words ⟨.bkzBestZ, u.val⟩ = BitVec.ofInt 64 (z u))
    (hZBound : ∀ u : Fin (stop - pos), |z u| < (2 : Int) ^ 63)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_DUAL_INSERT)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hK : s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let s := stop - pos
    have hstop' : pos + s ≤ k := by dsimp [s]; omega
    ∃ t bs bc cells' w3Words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ s * (45 * k + 65) + 8 ∧ bc ≤ s * (45 * k + 65) + 8 ∧
      t.pc = pcAt IDX_W3_DI_WHILE ∧
      W3Realizes cfg t heap live w3Live cells' w3Cells words w3Words' ∧
      HasBasisMat k (negateNegRowsAux pos hstop' (revCoord z) s le_rfl B) cells' ∧
      BaseNonBasisWideEq cells cells' ∧
      (∀ c : BkzCell, cells' (.bkz c) = cells (.bkz c)) ∧
      (∀ u : Fin s, w3Words' ⟨.w3DualY, u.val⟩ = BitVec.ofNat 64 (zAbs (revCoord z) u)) ∧
      (∀ w : W3Word, w.kind ≠ .w3DualY → w3Words' w = w3Words w) ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 := by
  intro s hstop'
  let sl := blk38Slices cfg hw3
  let y : Fin s → Int := revCoord z
  -- `6524`: `SLOT_U := 0`
  obtain ⟨sp0, hcp0, hpcp0, hrealp0, hU0, hslp0, hrp0⟩ := ex_w3_store_slot (slot := SLOT_U) (by omega) .x0
    (by unfold SLOT_U; decide) (codeSlice_at_eq sl.d0 0 (by decide) rfl) s0 hpc0 h29 hreal0 acc
  -- Induction on `fuel = s - u`
  have hLoop : ∀ (fuel u : Nat) (hfu : u + fuel = s)
      (curC : AnyCell → Int) (curW3W : W3Word → Word) (st : State),
      st.pc = pcAt IDX_W3_DI_NEG_HEAD →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      st.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k →
      st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos →
      st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s →
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u →
      W3Realizes cfg st heap live w3Live curC w3Cells words curW3W →
      HasBasisMat k (negateNegRowsAux pos hstop' y u (by omega) B) curC →
      BaseNonBasisWideEq cells curC →
      (∀ c : BkzCell, curC (.bkz c) = cells (.bkz c)) →
      (∀ t : Fin s, t.val < u → curW3W ⟨.w3DualY, t.val⟩ = BitVec.ofNat 64 (zAbs y t)) →
      (∀ w : W3Word, w.kind ≠ .w3DualY → curW3W w = w3Words w) →
      ∃ st' bs bc curC' curW3W',
        Cps (bkzImage cfg) regions st st' bs bc ∧
        bs ≤ fuel * (45 * k + 65) + 4 ∧ bc ≤ fuel * (45 * k + 65) + 4 ∧
        st'.pc = pcAt IDX_W3_DI_WHILE ∧
        W3Realizes cfg st' heap live w3Live curC' w3Cells words curW3W' ∧
        HasBasisMat k (negateNegRowsAux pos hstop' y s le_rfl B) curC' ∧
        BaseNonBasisWideEq cells curC' ∧
        (∀ c : BkzCell, curC' (.bkz c) = cells (.bkz c)) ∧
        (∀ t : Fin s, curW3W' ⟨.w3DualY, t.val⟩ = BitVec.ofNat 64 (zAbs y t)) ∧
        (∀ w : W3Word, w.kind ≠ .w3DualY → curW3W' w = w3Words w) ∧
        SlotsBelowEq heap 54 st st' ∧
        st'.getReg .x29 = BitVec.ofNat 64 heap ∧
        st'.getReg .x30 = st.getReg .x30 := by
    intro fuel
    induction fuel with
    | zero =>
      intro u hfu curC curW3W st hpc h29' hK' hP' hS' hU' hreal hmat hnbw hbkz hY hWO
      have hus : u = s := by omega
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.d0 1 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_S) (by omega) .x22 (by decide) (by unfold SLOT_S; decide)
        (codeSlice_at_eq sl.d0 2 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_NEG_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.d0 3 (by decide) rfl) (codeSlice_at_eq sl.d0 4 (by decide) rfl) t2 pc2
      have hge : ¬ ((t2.getReg .x21).toNat < (t2.getReg .x22).toNat) := by
        rw [r2 .x21 (by decide), r1_21, hU', r2_22, getMem_of_mem_eq m1 _, hS',
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ite_eq_right hge] at pc3
      have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
      subst hus
      exact ⟨t3, _, _, curC, curW3W, (c1.trans c2).trans c3, by omega, by omega, pc3, hreal.of_mem_eq hm03,
        hmat, hnbw, hbkz, fun t => hY t t.isLt, hWO, SlotsBelowEq.of_mem_eq hm03,
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29')),
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))⟩
    | succ fuel ih =>
      intro u hfu curC curW3W st hpc h29' hK' hP' hS' hU' hreal hmat hnbw hbkz hY hWO
      have hus : u < s := by omega
      let uFin : Fin s := ⟨u, hus⟩
      let revIdx : Nat := s - 1 - u
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.d0 1 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_S) (by omega) .x22 (by decide) (by unfold SLOT_S; decide)
        (codeSlice_at_eq sl.d0 2 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_NEG_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.d0 3 (by decide) rfl) (codeSlice_at_eq sl.d0 4 (by decide) rfl) t2 pc2
      have hlt : (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hU', r2_22, getMem_of_mem_eq m1 _, hS',
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ite_eq_left hlt] at pc3
      have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
      have h29_3 : t3.getReg .x29 = BitVec.ofNat 64 heap :=
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29'))
      have h30_3 : t3.getReg .x30 = st.getReg .x30 :=
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
      -- `6529..6546`: `x21 := s - 1 - u`, `x22 := u`, `x23 := bkzBestZ[s - 1 - u]`, `x24 := x23 >>> 63`
      obtain ⟨t4, c4, pc4, m4, r4_21, r4⟩ := ex_load_slot (slot := SLOT_S) (by omega) .x21 (by decide) (by unfold SLOT_S; decide)
        (codeSlice_at_eq sl.d0 5 (by decide) rfl) t3 pc3 h29_3 acc.toBkz
      obtain ⟨t5, c5, pc5, m5, r5_21, r5⟩ := ex_addi (by omega) .x21 .x21 (by decide) (-1)
        (codeSlice_at_eq sl.d0 6 (by decide) rfl) t4 pc4
      have h5_21 : t5.getReg .x21 = BitVec.ofNat 64 (s - 1) := by
        rw [r5_21, r4_21, getMem_of_mem_eq hm03 _, hS']
        exact bv64_add_neg1 (by omega) (by omega)
      obtain ⟨t6, c6, pc6, m6, r6_22, r6⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x22 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.d0 7 (by decide) rfl) t5 pc5
        ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h29_3)) acc.toBkz
      have h6_22 : t6.getReg .x22 = BitVec.ofNat 64 u :=
        r6_22.trans ((getMem_of_mem_eq (m5.trans (m4.trans hm03)) _).trans hU')
      obtain ⟨t7, c7, pc7, m7, r7_21, r7⟩ := ex_sub (by omega) .x21 .x21 .x22 (by decide)
        (codeSlice_at_eq sl.d0 8 (by decide) rfl) t6 pc6
      have h7_21 : t7.getReg .x21 = BitVec.ofNat 64 revIdx := by
        rw [r7_21, r6 .x21 (by decide), h5_21, h6_22]
        exact bv64_sub_ofNat (by omega) (by omega)
      have h29_7 : t7.getReg .x29 = BitVec.ofNat 64 heap :=
        (r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h29_3)))
      have h30_7 : t7.getReg .x30 = st.getReg .x30 :=
        (r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h30_3)))
      obtain ⟨t8, c8, pc8, m8, r8_18, r8⟩ := ex_loadWordAddrReg (by omega) .x18 .x21
        (by decide) (by decide) (by decide) (by decide)
        (BkzWordKind.bkzBestZ.base cfg) (bkzBestZ_base_lt hcfg) (by omega) sl.d1 t7 pc7 h29_7 h7_21
      have hm08 : t8.mem = st.mem := m8.trans (m7.trans (m6.trans (m5.trans (m4.trans hm03))))
      obtain ⟨t9, c9, pc9, m9, r9_23, r9⟩ := ex_w3_load_bkzWord (by omega) .x23 .x18 (by decide)
        (codeSlice_at_eq sl.d2 0 (by decide) rfl) t8 pc8 (hreal.of_mem_eq hm08) acc ⟨.bkzBestZ, revIdx⟩
        (by change revIdx < cfg.beta; omega) r8_18
      have h9_23 : t9.getReg .x23 = BitVec.ofInt 64 (y uFin) := by
        rw [r9_23]; exact hBestZ ⟨revIdx, by omega⟩
      obtain ⟨t10, c10, pc10, m10, r10_24, r10⟩ := ex_srli (by omega) .x24 .x23 (by decide) 63#6
        (codeSlice_at_eq sl.d2 1 (by decide) rfl) t9 pc9
      obtain ⟨t11, bs11, c11, hbs11, pc11, m11, r11⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_DI_STORE_POS; omega)
        .x24 .x0 (codeSlice_at_eq sl.d2 2 (by decide) rfl) (codeSlice_at_eq sl.d2 3 (by decide) rfl) t10 pc10
      have hm0_11 : t11.mem = st.mem := m11.trans (m10.trans (m9.trans hm08))
      have h29_11 : t11.getReg .x29 = BitVec.ofNat 64 heap :=
        (r11 .x29).trans ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide) (by decide)).trans h29_7)))
      have h30_11 : t11.getReg .x30 = st.getReg .x30 :=
        (r11 .x30).trans ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide)).trans ((r8 .x30 (by decide) (by decide)).trans h30_7)))
      have h11_22 : t11.getReg .x22 = BitVec.ofNat 64 u :=
        (r11 .x22).trans ((r10 .x22 (by decide)).trans ((r9 .x22 (by decide)).trans
          ((r8 .x22 (by decide) (by decide)).trans ((r7 .x22 (by decide)).trans h6_22))))
      have h11_23 : t11.getReg .x23 = BitVec.ofInt 64 (y uFin) :=
        (r11 .x23).trans ((r10 .x23 (by decide)).trans h9_23)
      have hy_bd : |y uFin| < (2 : Int) ^ 63 := hZBound ⟨revIdx, by omega⟩
      have hlo : -(2 : Int) ^ 63 < y uFin := by linarith [(abs_lt.mp hy_bd).1]
      have hhi : y uFin < (2 : Int) ^ 63 := (abs_lt.mp hy_bd).2
      have h10_24 : t10.getReg .x24 = BitVec.ofInt 64 (y uFin) >>> (63#6 : BitVec 6).toNat := by
        rw [r10_24, h9_23]
      -- Join at `IDX_W3_DI_NEG_TAIL` (`6610`) from both `y uFin < 0` and `0 ≤ y uFin` branches
      have hBranch : ∃ sT bsT bcT curC1,
          Cps (bkzImage cfg) regions t11 sT bsT bcT ∧
          bsT ≤ 45 * k + 30 ∧ bcT ≤ 45 * k + 30 ∧
          sT.pc = pcAt IDX_W3_DI_NEG_TAIL ∧
          W3Realizes cfg sT heap live w3Live curC1 w3Cells words
            (updateMap curW3W ⟨.w3DualY, u⟩ (BitVec.ofNat 64 (zAbs y uFin))) ∧
          HasBasisMat k (negateNegRowsAux pos hstop' y (u + 1) (by omega) B) curC1 ∧
          BaseNonBasisWideEq cells curC1 ∧
          (∀ c : BkzCell, curC1 (.bkz c) = cells (.bkz c)) ∧
          (∀ slot < 64, slot ≠ SLOT_R → sT.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot)) ∧
          sT.getReg .x29 = BitVec.ofNat 64 heap ∧
          sT.getReg .x30 = st.getReg .x30 := by
        by_cases hneg : y uFin < 0
        · have hne0 : t10.getReg .x24 ≠ t10.getReg .x0 := by
            rw [h10_24, MachineState.getReg_x0]
            intro hz; have := (srli63_ofInt_eq_zero_iff hlo hhi).mp hz; omega
          rw [ite_eq_left hne0] at pc11
          obtain ⟨b1, cb1, pcb1, mb1, rb1_23, rb1⟩ := ex_sub (by omega) .x23 .x0 .x23 (by decide)
            (codeSlice_at_eq sl.d2 4 (by decide) rfl) t11 pc11
          have hb1_23 : b1.getReg .x23 = BitVec.ofNat 64 (zAbs y uFin) := by
            rw [rb1_23, MachineState.getReg_x0, h11_23]; exact neg_ofInt_eq_ofNat_natAbs hneg hlo
          obtain ⟨b2, cb2, pcb2, mb2, rb2_19, rb2⟩ := ex_loadWordAddrReg (by omega) .x19 .x22
            (by decide) (by decide) (by decide) (by decide)
            (W3WordKind.w3DualY.base cfg) (w3DualY_base_lt hcfg) (by omega)
            sl.d3 b1 pcb1 ((rb1 .x29 (by decide)).trans h29_11) ((rb1 .x22 (by decide)).trans h11_22)
          obtain ⟨b3, cb3, pcb3, hrealb3, hctrlb3, rb3⟩ := ex_w3_store_word (by omega) .x19 .x23
            (codeSlice_at_eq sl.d4 0 (by decide) rfl) b2 pcb2 (hreal.of_mem_eq (mb2.trans (mb1.trans hm0_11)))
            acc ⟨.w3DualY, u⟩ (w3DualY_placed (by omega)) rb2_19
          have hb2_23 : b2.getReg .x23 = BitVec.ofNat 64 (zAbs y uFin) :=
            (rb2 .x23 (by decide) (by decide)).trans hb1_23
          rw [hb2_23] at hrealb3
          obtain ⟨b4, cb4, pcb4, hrealb4, hR4, hslb4, rb4⟩ := ex_w3_store_slot (slot := SLOT_R) (by omega) .x0
            (by unfold SLOT_R; decide) (codeSlice_at_eq sl.d4 1 (by decide) rfl) b3 pcb3
            ((rb3 .x29).trans ((rb2 .x29 (by decide) (by decide)).trans ((rb1 .x29 (by decide)).trans h29_11)))
            hrealb3 acc
          have hsl_0_b4 : ∀ slot < 64, slot ≠ SLOT_R → b4.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) :=
            fun slot hs hne => (hslb4 slot hs hne).trans ((hctrlb3 slot hs).trans (getMem_of_mem_eq (mb2.trans (mb1.trans hm0_11)) _))
          obtain ⟨b5, bsb5, bcb5, curC1, cb5, hbsb5, hbcb5, pcb5, hrealb5, hmatb5, hnbwb5, hbkzb5, hslb5, h29_b5, h30_b5⟩ :=
            blk38_neg_col_loop_at hw3 hk (by omega) acc (negateNegRowsAux pos hstop' y u (by omega) B) hmat
              b4 pcb4 ((rb4 .x29).trans ((rb3 .x29).trans ((rb2 .x29 (by decide) (by decide)).trans ((rb1 .x29 (by decide)).trans h29_11))))
              ((hsl_0_b4 SLOT_K (by unfold SLOT_K; decide) (by decide)).trans hK')
              ((hsl_0_b4 SLOT_POS (by unfold SLOT_POS; decide) (by decide)).trans hP')
              ((hsl_0_b4 SLOT_U (by unfold SLOT_U; decide) (by decide)).trans hU')
              (hR4.trans (MachineState.getReg_x0 b3)) hrealb4
          have hmat_next : HasBasisMat k (negateNegRowsAux pos hstop' y (u + 1) (by omega) B) curC1 := by
            unfold negateNegRowsAux; rw [ite_eq_left hneg]; exact hmatb5
          refine ⟨b5, _, _, curC1, (((cb1.trans cb2).trans cb3).trans cb4).trans cb5,
            by omega, by omega, pcb5, hrealb5, hmat_next, hnbw.trans hnbwb5,
            fun c => (hbkzb5 c).trans (hbkz c),
            fun slot hs hne => (hslb5 slot hs hne).trans (hsl_0_b4 slot hs hne), h29_b5,
            h30_b5.trans ((rb4 .x30).trans ((rb3 .x30).trans ((rb2 .x30 (by decide) (by decide)).trans ((rb1 .x30 (by decide)).trans h30_11))))⟩
        · have hnn : 0 ≤ y uFin := by omega
          have heq0 : ¬ (t10.getReg .x24 ≠ t10.getReg .x0) := by
            rw [h10_24, MachineState.getReg_x0]; push_neg; exact (srli63_ofInt_eq_zero_iff hlo hhi).mpr hnn
          rw [ite_eq_right heq0] at pc11
          obtain ⟨b1, cb1, pcb1, mb1, rb1_19, rb1⟩ := ex_loadWordAddrReg (by omega) .x19 .x22
            (by decide) (by decide) (by decide) (by decide)
            (W3WordKind.w3DualY.base cfg) (w3DualY_base_lt hcfg) (by omega) sl.d8 t11 pc11 h29_11 h11_22
          obtain ⟨b2, cb2, pcb2, hrealb2, hctrlb2, rb2⟩ := ex_w3_store_word (by omega) .x19 .x23
            (codeSlice_at_eq sl.d9 0 (by decide) rfl) b1 pcb1 (hreal.of_mem_eq (mb1.trans hm0_11))
            acc ⟨.w3DualY, u⟩ (w3DualY_placed (by omega)) rb1_19
          have hb1_23 : b1.getReg .x23 = BitVec.ofNat 64 (zAbs y uFin) :=
            ((rb1 .x23 (by decide) (by decide)).trans h11_23).trans (ofInt_eq_ofNat_natAbs hnn)
          rw [hb1_23] at hrealb2
          have hmat_next : HasBasisMat k (negateNegRowsAux pos hstop' y (u + 1) (by omega) B) curC := by
            unfold negateNegRowsAux; rw [ite_eq_right hneg]; exact hmat
          refine ⟨b2, _, _, curC, cb1.trans cb2, by omega, by omega, pcb2, hrealb2, hmat_next, hnbw, hbkz,
            fun slot hs _ => (hctrlb2 slot hs).trans (getMem_of_mem_eq (mb1.trans hm0_11) _),
            (rb2 .x29).trans ((rb1 .x29 (by decide) (by decide)).trans h29_11),
            (rb2 .x30).trans ((rb1 .x30 (by decide) (by decide)).trans h30_11)⟩
      obtain ⟨sT, bsT, bcT, curC1, hcT, hbsT, hbcT, hpcT, hrealT, hmatT, hnbwT, hbkzT, hslT, h29_T, h30_T⟩ := hBranch
      -- `6610..6613`: `SLOT_U := u + 1; JAL x0 NEG_HEAD`
      obtain ⟨e1, ce1, pce1, me1, re1_21, re1⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.d9 1 (by decide) rfl) sT hpcT h29_T acc.toBkz
      obtain ⟨e2, ce2, pce2, me2, re2_21, re2⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
        (codeSlice_at_eq sl.d9 2 (by decide) rfl) e1 pce1
      have he2_21 : e2.getReg .x21 = BitVec.ofNat 64 (u + 1) := by
        rw [re2_21, re1_21, hslT SLOT_U (by unfold SLOT_U; decide) (by decide), hU',
            show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      obtain ⟨e3, ce3, pce3, hreale3, hU3, hsle3, re3⟩ := ex_w3_store_slot (slot := SLOT_U) (by omega) .x21
        (by unfold SLOT_U; decide) (codeSlice_at_eq sl.d9 3 (by decide) rfl)
        e2 pce2 ((re2 .x29 (by decide)).trans ((re1 .x29 (by decide)).trans h29_T))
        (hrealT.of_mem_eq (me2.trans me1)) acc
      obtain ⟨e4, ce4, pce4, me4, re4⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DI_NEG_HEAD; omega)
        (codeSlice_at_eq sl.d9 4 (by decide) rfl) e3 pce3
      have hsl_0_e4 : SlotsBelowEq heap 54 st e4 := fun slot hsl => by
        have hs64 : slot < 64 := by omega
        exact (getMem_of_mem_eq me4 _).trans ((hsle3 slot hs64 (by unfold SLOT_U; omega)).trans
          ((getMem_of_mem_eq (me2.trans me1) _).trans (hslT slot hs64 (by unfold SLOT_R; omega))))
      let curW3W1 := updateMap curW3W ⟨.w3DualY, u⟩ (BitVec.ofNat 64 (zAbs y uFin))
      have hY1 : ∀ t : Fin s, t.val < u + 1 → curW3W1 ⟨.w3DualY, t.val⟩ = BitVec.ofNat 64 (zAbs y t) := by
        intro t ht
        by_cases htu : t.val = u
        · have heq : t = uFin := Fin.ext htu; subst heq; simp [curW3W1, updateMap, uFin]
        · have hne : (W3Word.mk .w3DualY t.val) ≠ ⟨.w3DualY, u⟩ := by intro h; injection h; omega
          simp only [curW3W1, updateMap, hne, ↓reduceIte]; exact hY t (by omega)
      have hWO1 : ∀ w : W3Word, w.kind ≠ .w3DualY → curW3W1 w = w3Words w := by
        intro w hne
        have hne' : w ≠ ⟨.w3DualY, u⟩ := fun h => hne (congrArg W3Word.kind h)
        simp only [curW3W1, updateMap, hne', ↓reduceIte]; exact hWO w hne
      obtain ⟨e5, bse5, bce5, curC2, curW3W2, ce5, hbse5, hbce5, pce5, hreale5, hmat5, hnbw5, hbkz5, hY5, hWO5, hsle5, h29_5, h30_5⟩ :=
        ih (u + 1) (by omega) curC1 curW3W1 e4 pce4
          ((re4 .x29).trans ((re3 .x29).trans ((re2 .x29 (by decide)).trans ((re1 .x29 (by decide)).trans h29_T))))
          ((hsl_0_e4 SLOT_K (by unfold SLOT_K; decide)).trans hK')
          ((hsl_0_e4 SLOT_POS (by unfold SLOT_POS; decide)).trans hP')
          ((hsl_0_e4 SLOT_S (by unfold SLOT_S; decide)).trans hS')
          ((getMem_of_mem_eq me4 _).trans (hU3.trans he2_21)) (hreale3.of_mem_eq me4) hmatT hnbwT hbkzT hY1 hWO1
      have hcps_step := (((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans hcT).trans (((ce1.trans ce2).trans ce3).trans ce4)
      have hfuel_neg : (fuel + 1) * (45 * k + 65) = fuel * (45 * k + 65) + (45 * k + 65) := by ring
      exact ⟨e5, _, _, curC2, curW3W2, hcps_step.trans ce5, by omega, by omega, pce5, hreale5,
        hmat5, hnbw5, hbkz5, hY5, hWO5, hsl_0_e4.trans hsle5, h29_5,
        h30_5.trans ((re4 .x30).trans ((re3 .x30).trans ((re2 .x30 (by decide)).trans ((re1 .x30 (by decide)).trans h30_T))))⟩
  obtain ⟨stEnd, bsEnd, bcEnd, cellsEnd, w3WordsEnd, hcEnd, hbsEnd, hbcEnd, hpcEnd, hrealEnd, hmatEnd, hnbwEnd, hbkzEnd, hYEnd, hWOEnd, hslEnd, h29_End, h30_End⟩ :=
    hLoop s 0 (by omega) cells w3Words sp0 hpcp0 ((hrp0 .x29).trans h29)
      ((hslp0 SLOT_K (by unfold SLOT_K; decide) (by decide)).trans hK)
      ((hslp0 SLOT_POS (by unfold SLOT_POS; decide) (by decide)).trans hPos)
      ((hslp0 SLOT_S (by unfold SLOT_S; decide) (by decide)).trans hS)
      (hU0.trans (MachineState.getReg_x0 s0)) hrealp0
      (by simpa [negateNegRowsAux] using hB) (BaseNonBasisWideEq.refl cells) (fun _ => rfl)
      (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => rfl)
  have hsl_p0 : SlotsBelowEq heap 54 s0 sp0 := fun slot hsl => hslp0 slot (by omega) (by unfold SLOT_U; omega)
  exact ⟨stEnd, _, _, cellsEnd, w3WordsEnd, hcp0.trans hcEnd, by omega, by omega, hpcEnd, hrealEnd,
    hmatEnd, hnbwEnd, hbkzEnd, hYEnd, hWOEnd,
    hsl_p0.trans hslEnd, h29_End,
    h30_End.trans (hrp0 .x30)⟩

/-- Top-2 index scanner (`6614..6687`) inside `blk38_dualInsert`:
reads `w3DualY[0..s-1]` (`curY : Fin s → Nat`, each `< 2^64`) and stores
`(i, j) = DualInsertMath.findTop2 hs curY` into `SLOT_W3_I (62)` and `SLOT_W3_J (63)`! -/
private theorem blk38_findTop2_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap s : Nat} (hs : 2 ≤ s)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hsD : s ≤ dualNuDim cfg) (hs1024 : s ≤ 1024)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (curY : Fin s → Nat) (hYlt : ∀ u : Fin s, curY u < 2 ^ 64)
    (hYMem : ∀ u : Fin s, w3Words ⟨.w3DualY, u.val⟩ = BitVec.ofNat 64 (curY u))
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_DI_WHILE)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let p := findTop2 hs curY
    ∃ t bs,
      Cps (bkzImage cfg) regions s0 t bs bs ∧
      bs ≤ 55 * s + 25 ∧
      t.pc = pcAt IDX_W3_DI_SCAN_EXIT ∧
      W3Realizes cfg t heap live w3Live cells w3Cells words w3Words ∧
      t.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 p.1.val ∧
      t.getMem (slotAddress heap SLOT_W3_J) = BitVec.ofNat 64 p.2.val ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 := by
  intro p
  let sl := blk38Slices cfg hw3
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  let initP : Fin s × Fin s := if curY i1 ≤ curY i0 then (i0, i1) else (i1, i0)
  -- `6614..6632`: initialize `(SLOT_W3_I, SLOT_W3_J) := initP`, then `6633..6634`: `SLOT_U := 2`
  obtain ⟨a1, ca1, pca1, ma1, ra1_18, ra1⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3DualY.base cfg) 0 (by have := w3DualY_base_lt hcfg; omega) sl.d10 s0 hpc0 h29
  obtain ⟨a2, ca2, pca2, ma2, ra2_21, ra2⟩ := ex_w3_load_word (by omega) .x21 .x18 (by decide)
    (codeSlice_at_eq sl.d11 0 (by decide) rfl) a1 pca1 (hreal0.of_mem_eq ma1) acc ⟨.w3DualY, 0⟩ (w3DualY_placed (by omega)) ra1_18
  obtain ⟨a3, ca3, pca3, ma3, ra3_22, ra3⟩ := ex_w3_load_word_off (by omega) .x22 .x18 (by decide) (k := 1) (by decide)
    (codeSlice_at_eq sl.d11 1 (by decide) rfl) a2 pca2 (hreal0.of_mem_eq (ma2.trans ma1)) acc .w3DualY (w3DualY_placed (by omega))
    ((ra2 .x18 (by decide)).trans ra1_18)
  obtain ⟨a4, bsa4, ca4, hbsa4, pca4, ma4, ra4⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_INIT_01; omega)
    .x21 .x22 (codeSlice_at_eq sl.d11 2 (by decide) rfl) (codeSlice_at_eq sl.d11 3 (by decide) rfl) a3 pca3
  have ha3_21 : a3.getReg .x21 = BitVec.ofNat 64 (curY i0) :=
    (ra3 .x21 (by decide)).trans (ra2_21.trans (hYMem i0))
  have ha3_22 : a3.getReg .x22 = BitVec.ofNat 64 (curY i1) :=
    ra3_22.trans (hYMem i1)
  have hm0_a4 : a4.mem = s0.mem := ma4.trans (ma3.trans (ma2.trans ma1))
  have h29_a4 : a4.getReg .x29 = BitVec.ofNat 64 heap :=
    (ra4 .x29).trans ((ra3 .x29 (by decide)).trans ((ra2 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans h29)))
  have h30_a4 : a4.getReg .x30 = s0.getReg .x30 :=
    (ra4 .x30).trans ((ra3 .x30 (by decide)).trans ((ra2 .x30 (by decide)).trans (ra1 .x30 (by decide))))
  have hInit : ∃ sI bsI,
      Cps (bkzImage cfg) regions a4 sI bsI bsI ∧ bsI ≤ 4 ∧
      sI.pc = pcAt IDX_W3_DI_SCAN_INIT ∧
      W3Realizes cfg sI heap live w3Live cells w3Cells words w3Words ∧
      sI.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 initP.1.val ∧
      sI.getMem (slotAddress heap SLOT_W3_J) = BitVec.ofNat 64 initP.2.val ∧
      SlotsBelowEq heap 54 s0 sI ∧
      sI.getReg .x29 = BitVec.ofNat 64 heap ∧
      sI.getReg .x30 = s0.getReg .x30 := by
    by_cases hle : curY i1 ≤ curY i0
    · have hnot : ¬ ((a3.getReg .x21).toNat < (a3.getReg .x22).toNat) := by
        rw [ha3_21, ha3_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (hYlt i0), Nat.mod_eq_of_lt (hYlt i1)]; omega
      rw [ite_eq_right hnot] at pca4
      obtain ⟨b1, cb1, pcb1, hrealb1, hI1, hslb1, rb1⟩ := ex_w3_store_slot (slot := SLOT_W3_I) (by omega) .x0
        (by unfold SLOT_W3_I; decide) (codeSlice_at_eq sl.d11 8 (by decide) rfl) a4 pca4 h29_a4 (hreal0.of_mem_eq hm0_a4) acc
      obtain ⟨b2, cb2, pcb2, mb2, rb2_23, rb2⟩ := ex_addi (by omega) .x23 .x0 (by decide) 1
        (codeSlice_at_eq sl.d11 9 (by decide) rfl) b1 pcb1
      obtain ⟨b3, cb3, pcb3, hrealb3, hJ3, hslb3, rb3⟩ := ex_w3_store_slot (slot := SLOT_W3_J) (by omega) .x23
        (by unfold SLOT_W3_J; decide) (codeSlice_at_eq sl.d11 10 (by decide) rfl) b2 pcb2
        ((rb2 .x29 (by decide)).trans ((rb1 .x29).trans h29_a4)) (hrealb1.of_mem_eq mb2) acc
      have hinit_eq : initP = (i0, i1) := by dsimp [initP]; rw [ite_eq_left hle]
      rw [hinit_eq]
      refine ⟨b3, _, (cb1.trans cb2).trans cb3, by omega, pcb3, hrealb3,
        (hslb3 SLOT_W3_I (by unfold SLOT_W3_I; decide) (by decide)).trans ((getMem_of_mem_eq mb2 _).trans (hI1.trans (MachineState.getReg_x0 a4))),
        hJ3.trans (by rw [rb2_23, MachineState.getReg_x0]; rfl),
        fun slot hsl => (hslb3 slot (by omega) (by unfold SLOT_W3_J; omega)).trans
          ((getMem_of_mem_eq mb2 _).trans ((hslb1 slot (by omega) (by unfold SLOT_W3_I; omega)).trans (getMem_of_mem_eq hm0_a4 _))),
        (rb3 .x29).trans ((rb2 .x29 (by decide)).trans ((rb1 .x29).trans h29_a4)),
        (rb3 .x30).trans ((rb2 .x30 (by decide)).trans ((rb1 .x30).trans h30_a4))⟩
    · have hlt : (a3.getReg .x21).toNat < (a3.getReg .x22).toNat := by
        rw [ha3_21, ha3_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (hYlt i0), Nat.mod_eq_of_lt (hYlt i1)]; omega
      rw [ite_eq_left hlt] at pca4
      obtain ⟨b1, cb1, pcb1, mb1, rb1_23, rb1⟩ := ex_addi (by omega) .x23 .x0 (by decide) 1
        (codeSlice_at_eq sl.d11 4 (by decide) rfl) a4 pca4
      obtain ⟨b2, cb2, pcb2, hrealb2, hI2, hslb2, rb2⟩ := ex_w3_store_slot (slot := SLOT_W3_I) (by omega) .x23
        (by unfold SLOT_W3_I; decide) (codeSlice_at_eq sl.d11 5 (by decide) rfl) b1 pcb1
        ((rb1 .x29 (by decide)).trans h29_a4) (hreal0.of_mem_eq (mb1.trans hm0_a4)) acc
      obtain ⟨b3, cb3, pcb3, hrealb3, hJ3, hslb3, rb3⟩ := ex_w3_store_slot (slot := SLOT_W3_J) (by omega) .x0
        (by unfold SLOT_W3_J; decide) (codeSlice_at_eq sl.d11 6 (by decide) rfl) b2 pcb2
        ((rb2 .x29).trans ((rb1 .x29 (by decide)).trans h29_a4)) hrealb2 acc
      obtain ⟨b4, cb4, pcb4, mb4, rb4⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DI_SCAN_INIT; omega)
        (codeSlice_at_eq sl.d11 7 (by decide) rfl) b3 pcb3
      have hinit_eq : initP = (i1, i0) := by dsimp [initP]; rw [ite_eq_right hle]
      rw [hinit_eq]
      refine ⟨b4, _, ((cb1.trans cb2).trans cb3).trans cb4, by omega, pcb4, hrealb3.of_mem_eq mb4,
        (getMem_of_mem_eq mb4 _).trans ((hslb3 SLOT_W3_I (by unfold SLOT_W3_I; decide) (by decide)).trans
          (hI2.trans (by rw [rb1_23, MachineState.getReg_x0]; rfl))),
        (getMem_of_mem_eq mb4 _).trans (hJ3.trans (MachineState.getReg_x0 b2)),
        fun slot hsl => (getMem_of_mem_eq mb4 _).trans ((hslb3 slot (by omega) (by unfold SLOT_W3_J; omega)).trans
          ((hslb2 slot (by omega) (by unfold SLOT_W3_I; omega)).trans (getMem_of_mem_eq (mb1.trans hm0_a4) _))),
        (rb4 .x29).trans ((rb3 .x29).trans ((rb2 .x29).trans ((rb1 .x29 (by decide)).trans h29_a4))),
        (rb4 .x30).trans ((rb3 .x30).trans ((rb2 .x30).trans ((rb1 .x30 (by decide)).trans h30_a4)))⟩
  obtain ⟨sI, bsI, hcI, hbsI, hpcI, hrealI, hI_init, hJ_init, hslI, h29_I, h30_I⟩ := hInit
  -- `6633..6634`: `SLOT_U := 2`
  obtain ⟨sU1, hcU1, hpcU1, hmU1, hrU1_21, hrU1⟩ := ex_addi (by omega) .x21 .x0 (by decide) 2
    (codeSlice_at_eq sl.d11 11 (by decide) rfl) sI hpcI
  obtain ⟨sU2, hcU2, hpcU2, hrealU2, hU_init, hslU2, hrU2⟩ := ex_w3_store_slot (slot := SLOT_U) (by omega) .x21
    (by unfold SLOT_U; decide) (codeSlice_at_eq sl.d11 12 (by decide) rfl) sU1 hpcU1
    ((hrU1 .x29 (by decide)).trans h29_I) (hrealI.of_mem_eq hmU1) acc
  -- Scan loop `m = 2 .. s - 1` (induction on `fuel = s - m`)
  have hScan : ∀ (fuel m : Nat) (hfm : m + fuel = s) (curP : Fin s × Fin s) (st : State),
      st.pc = pcAt IDX_W3_DI_SCAN_HEAD →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s →
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 m →
      st.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 curP.1.val →
      st.getMem (slotAddress heap SLOT_W3_J) = BitVec.ofNat 64 curP.2.val →
      W3Realizes cfg st heap live w3Live cells w3Cells words w3Words →
      let finalP := ((List.finRange s).drop m).foldl (findTop2Step curY) curP
      ∃ st' bs,
        Cps (bkzImage cfg) regions st st' bs bs ∧
        bs ≤ 55 * fuel + 4 ∧
        st'.pc = pcAt IDX_W3_DI_SCAN_EXIT ∧
        W3Realizes cfg st' heap live w3Live cells w3Cells words w3Words ∧
        st'.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 finalP.1.val ∧
        st'.getMem (slotAddress heap SLOT_W3_J) = BitVec.ofNat 64 finalP.2.val ∧
        SlotsBelowEq heap 54 st st' ∧
        st'.getReg .x29 = BitVec.ofNat 64 heap ∧
        st'.getReg .x30 = st.getReg .x30 := by
    intro fuel
    induction fuel with
    | zero =>
      intro m hfm curP st hpc h29' hS' hU' hI' hJ' hreal
      have hge_len : (List.finRange s).length ≤ m := by simp; omega
      simp only [List.drop_eq_nil_of_le hge_len, List.foldl_nil]
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.d11 13 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_S) (by omega) .x22 (by decide) (by unfold SLOT_S; decide)
        (codeSlice_at_eq sl.d11 14 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_SCAN_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.d11 15 (by decide) rfl) (codeSlice_at_eq sl.d11 16 (by decide) rfl) t2 pc2
      have hge : ¬ ((t2.getReg .x21).toNat < (t2.getReg .x22).toNat) := by
        rw [r2 .x21 (by decide), r1_21, hU', r2_22, getMem_of_mem_eq m1 _, hS',
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ite_eq_right hge] at pc3
      have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
      exact ⟨t3, _, (c1.trans c2).trans c3, by omega, pc3, hreal.of_mem_eq hm03,
        (getMem_of_mem_eq hm03 _).trans hI', (getMem_of_mem_eq hm03 _).trans hJ', SlotsBelowEq.of_mem_eq hm03,
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29')),
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))⟩
    | succ fuel ih =>
      intro m hfm curP st hpc h29' hS' hU' hI' hJ' hreal
      have hms : m < s := by omega
      let mFin : Fin s := ⟨m, hms⟩
      have hdrop : (List.finRange s).drop m = mFin :: (List.finRange s).drop (m + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]; simp [mFin]
      simp only [hdrop, List.foldl_cons]
      -- `6635..6664`: load `y[m]`, `y[curP.1]`, compare `y[curP.1] < y[m]`
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.d11 13 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_S) (by omega) .x22 (by decide) (by unfold SLOT_S; decide)
        (codeSlice_at_eq sl.d11 14 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_SCAN_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.d11 15 (by decide) rfl) (codeSlice_at_eq sl.d11 16 (by decide) rfl) t2 pc2
      have hlt : (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hU', r2_22, getMem_of_mem_eq m1 _, hS',
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ite_eq_left hlt] at pc3
      have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
      have h29_3 : t3.getReg .x29 = BitVec.ofNat 64 heap :=
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29'))
      have h30_3 : t3.getReg .x30 = st.getReg .x30 :=
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
      obtain ⟨t4, c4, pc4, m4, r4_21, r4⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.d11 17 (by decide) rfl) t3 pc3 h29_3 acc.toBkz
      have h4_21 : t4.getReg .x21 = BitVec.ofNat 64 m := r4_21.trans ((getMem_of_mem_eq hm03 _).trans hU')
      obtain ⟨t5, c5, pc5, m5, r5_18, r5⟩ := ex_loadWordAddrReg (by omega) .x18 .x21
        (by decide) (by decide) (by decide) (by decide)
        (W3WordKind.w3DualY.base cfg) (w3DualY_base_lt hcfg) (by omega)
        sl.d12 t4 pc4 ((r4 .x29 (by decide)).trans h29_3) h4_21
      obtain ⟨t6, c6, pc6, m6, r6_22, r6⟩ := ex_w3_load_word (by omega) .x22 .x18 (by decide)
        (codeSlice_at_eq sl.d13 0 (by decide) rfl) t5 pc5 (hreal.of_mem_eq (m5.trans (m4.trans hm03)))
        acc ⟨.w3DualY, m⟩ (w3DualY_placed (by omega)) r5_18
      have h6_22 : t6.getReg .x22 = BitVec.ofNat 64 (curY mFin) := r6_22.trans (hYMem mFin)
      obtain ⟨t7, c7, pc7, m7, r7_23, r7⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x23 (by decide) (by unfold SLOT_W3_I; decide)
        (codeSlice_at_eq sl.d13 1 (by decide) rfl) t6 pc6
        ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide) (by decide)).trans ((r4 .x29 (by decide)).trans h29_3))) acc.toBkz
      have hm07 : t7.mem = st.mem := m7.trans (m6.trans (m5.trans (m4.trans hm03)))
      have h7_23 : t7.getReg .x23 = BitVec.ofNat 64 curP.1.val :=
        r7_23.trans ((getMem_of_mem_eq (m6.trans (m5.trans (m4.trans hm03))) _).trans hI')
      have h29_7 : t7.getReg .x29 = BitVec.ofNat 64 heap :=
        (r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide) (by decide)).trans ((r4 .x29 (by decide)).trans h29_3)))
      have h30_7 : t7.getReg .x30 = st.getReg .x30 :=
        (r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide) (by decide)).trans ((r4 .x30 (by decide)).trans h30_3)))
      obtain ⟨t8, c8, pc8, m8, r8_19, r8⟩ := ex_loadWordAddrReg (by omega) .x19 .x23
        (by decide) (by decide) (by decide) (by decide)
        (W3WordKind.w3DualY.base cfg) (w3DualY_base_lt hcfg) (by have := curP.1.isLt; omega) sl.d14 t7 pc7 h29_7 h7_23
      obtain ⟨t9, c9, pc9, m9, r9_24, r9⟩ := ex_w3_load_word (by omega) .x24 .x19 (by decide)
        (codeSlice_at_eq sl.d15 0 (by decide) rfl) t8 pc8 (hreal.of_mem_eq (m8.trans hm07))
        acc ⟨.w3DualY, curP.1.val⟩ (w3DualY_placed (by have := curP.1.isLt; omega)) r8_19
      obtain ⟨t10, bs10, c10, hbs10, pc10, m10, r10⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_CHK_J; omega)
        .x24 .x22 (codeSlice_at_eq sl.d15 1 (by decide) rfl) (codeSlice_at_eq sl.d15 2 (by decide) rfl) t9 pc9
      have hm0_10 : t10.mem = st.mem := m10.trans (m9.trans (m8.trans hm07))
      have h29_10 : t10.getReg .x29 = BitVec.ofNat 64 heap :=
        (r10 .x29).trans ((r9 .x29 (by decide)).trans ((r8 .x29 (by decide) (by decide)).trans h29_7))
      have h30_10 : t10.getReg .x30 = st.getReg .x30 :=
        (r10 .x30).trans ((r9 .x30 (by decide)).trans ((r8 .x30 (by decide) (by decide)).trans h30_7))
      have h9_24 : t9.getReg .x24 = BitVec.ofNat 64 (curY curP.1) := r9_24.trans (hYMem curP.1)
      have h9_22 : t9.getReg .x22 = BitVec.ofNat 64 (curY mFin) :=
        (r9 .x22 (by decide)).trans ((r8 .x22 (by decide) (by decide)).trans ((r7 .x22 (by decide)).trans h6_22))
      have h10_21 : t10.getReg .x21 = BitVec.ofNat 64 m :=
        (r10 .x21).trans ((r9 .x21 (by decide)).trans ((r8 .x21 (by decide) (by decide)).trans
          ((r7 .x21 (by decide)).trans ((r6 .x21 (by decide)).trans ((r5 .x21 (by decide) (by decide)).trans h4_21)))))
      have h10_22 : t10.getReg .x22 = BitVec.ofNat 64 (curY mFin) := (r10 .x22).trans h9_22
      have h10_23 : t10.getReg .x23 = BitVec.ofNat 64 curP.1.val :=
        (r10 .x23).trans ((r9 .x23 (by decide)).trans ((r8 .x23 (by decide) (by decide)).trans h7_23))
      -- Reach `IDX_W3_DI_SCAN_TAIL` (`6683`) with `(SLOT_W3_I, SLOT_W3_J) = findTop2Step curY curP mFin`
      have hUpd : ∃ sT bsT,
          Cps (bkzImage cfg) regions t10 sT bsT bsT ∧ bsT ≤ 16 ∧
          sT.pc = pcAt IDX_W3_DI_SCAN_TAIL ∧
          W3Realizes cfg sT heap live w3Live cells w3Cells words w3Words ∧
          sT.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 (findTop2Step curY curP mFin).1.val ∧
          sT.getMem (slotAddress heap SLOT_W3_J) = BitVec.ofNat 64 (findTop2Step curY curP mFin).2.val ∧
          SlotsBelowEq heap 62 st sT ∧
          sT.getReg .x29 = BitVec.ofNat 64 heap ∧
          sT.getReg .x30 = st.getReg .x30 := by
        by_cases h1 : curY curP.1 < curY mFin
        · have hlt1 : (t9.getReg .x24).toNat < (t9.getReg .x22).toNat := by
            rw [h9_24, h9_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (hYlt curP.1), Nat.mod_eq_of_lt (hYlt mFin)]; exact h1
          rw [ite_eq_left hlt1] at pc10
          obtain ⟨b1, cb1, pcb1, hrealb1, hJ1, hslb1, rb1⟩ := ex_w3_store_slot (slot := SLOT_W3_J) (by omega) .x23
            (by unfold SLOT_W3_J; decide) (codeSlice_at_eq sl.d15 3 (by decide) rfl) t10 pc10 h29_10 (hreal.of_mem_eq hm0_10) acc
          obtain ⟨b2, cb2, pcb2, hrealb2, hI2, hslb2, rb2⟩ := ex_w3_store_slot (slot := SLOT_W3_I) (by omega) .x21
            (by unfold SLOT_W3_I; decide) (codeSlice_at_eq sl.d15 4 (by decide) rfl) b1 pcb1 ((rb1 .x29).trans h29_10) hrealb1 acc
          obtain ⟨b3, cb3, pcb3, mb3, rb3⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DI_SCAN_TAIL; omega)
            (codeSlice_at_eq sl.d15 5 (by decide) rfl) b2 pcb2
          have hstep_eq : findTop2Step curY curP mFin = (mFin, curP.1) := by dsimp [findTop2Step]; rw [ite_eq_left h1]
          rw [hstep_eq]
          refine ⟨b3, _, (cb1.trans cb2).trans cb3, by omega, pcb3, hrealb2.of_mem_eq mb3,
            (getMem_of_mem_eq mb3 _).trans (hI2.trans ((rb1 .x21).trans h10_21)),
            (getMem_of_mem_eq mb3 _).trans ((hslb2 SLOT_W3_J (by unfold SLOT_W3_J; decide) (by decide)).trans (hJ1.trans h10_23)),
            fun slot hsl => (getMem_of_mem_eq mb3 _).trans ((hslb2 slot (by omega) (by unfold SLOT_W3_I; omega)).trans
              ((hslb1 slot (by omega) (by unfold SLOT_W3_J; omega)).trans (getMem_of_mem_eq hm0_10 _))),
            (rb3 .x29).trans ((rb2 .x29).trans ((rb1 .x29).trans h29_10)),
            (rb3 .x30).trans ((rb2 .x30).trans ((rb1 .x30).trans h30_10))⟩
        · have hnot1 : ¬ ((t9.getReg .x24).toNat < (t9.getReg .x22).toNat) := by
            rw [h9_24, h9_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (hYlt curP.1), Nat.mod_eq_of_lt (hYlt mFin)]; exact h1
          rw [ite_eq_right hnot1] at pc10
          obtain ⟨b1, cb1, pcb1, mb1, rb1_23, rb1⟩ := ex_load_slot (slot := SLOT_W3_J) (by omega) .x23 (by decide) (by unfold SLOT_W3_J; decide)
            (codeSlice_at_eq sl.d15 6 (by decide) rfl) t10 pc10 h29_10 acc.toBkz
          have hb1_23 : b1.getReg .x23 = BitVec.ofNat 64 curP.2.val := rb1_23.trans ((getMem_of_mem_eq hm0_10 _).trans hJ')
          obtain ⟨b2, cb2, pcb2, mb2, rb2_19, rb2⟩ := ex_loadWordAddrReg (by omega) .x19 .x23
            (by decide) (by decide) (by decide) (by decide)
            (W3WordKind.w3DualY.base cfg) (w3DualY_base_lt hcfg) (by have := curP.2.isLt; omega)
            sl.d16 b1 pcb1 ((rb1 .x29 (by decide)).trans h29_10) hb1_23
          obtain ⟨b3, cb3, pcb3, mb3, rb3_24, rb3⟩ := ex_w3_load_word (by omega) .x24 .x19 (by decide)
            (codeSlice_at_eq sl.d17 0 (by decide) rfl) b2 pcb2 (hreal.of_mem_eq (mb2.trans (mb1.trans hm0_10)))
            acc ⟨.w3DualY, curP.2.val⟩ (w3DualY_placed (by have := curP.2.isLt; omega)) rb2_19
          obtain ⟨b4, bsb4, cb4, hbsb4, pcb4, mb4, rb4⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_SCAN_TAIL; omega)
            .x24 .x22 (codeSlice_at_eq sl.d17 1 (by decide) rfl) (codeSlice_at_eq sl.d17 2 (by decide) rfl) b3 pcb3
          have hm0_b4 : b4.mem = st.mem := mb4.trans (mb3.trans (mb2.trans (mb1.trans hm0_10)))
          have h29_b4 : b4.getReg .x29 = BitVec.ofNat 64 heap :=
            (rb4 .x29).trans ((rb3 .x29 (by decide)).trans ((rb2 .x29 (by decide) (by decide)).trans ((rb1 .x29 (by decide)).trans h29_10)))
          have h30_b4 : b4.getReg .x30 = st.getReg .x30 :=
            (rb4 .x30).trans ((rb3 .x30 (by decide)).trans ((rb2 .x30 (by decide) (by decide)).trans ((rb1 .x30 (by decide)).trans h30_10)))
          have hb3_24 : b3.getReg .x24 = BitVec.ofNat 64 (curY curP.2) := rb3_24.trans (hYMem curP.2)
          have hb3_22 : b3.getReg .x22 = BitVec.ofNat 64 (curY mFin) :=
            (rb3 .x22 (by decide)).trans ((rb2 .x22 (by decide) (by decide)).trans ((rb1 .x22 (by decide)).trans h10_22))
          by_cases h2 : curY curP.2 < curY mFin
          · have hlt2 : (b3.getReg .x24).toNat < (b3.getReg .x22).toNat := by
              rw [hb3_24, hb3_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (hYlt curP.2), Nat.mod_eq_of_lt (hYlt mFin)]; exact h2
            rw [ite_eq_left hlt2] at pcb4
            obtain ⟨b5, cb5, pcb5, hrealb5, hJ5, hslb5, rb5⟩ := ex_w3_store_slot (slot := SLOT_W3_J) (by omega) .x21
              (by unfold SLOT_W3_J; decide) (codeSlice_at_eq sl.d17 3 (by decide) rfl) b4 pcb4 h29_b4 (hreal.of_mem_eq hm0_b4) acc
            have hb4_21 : b4.getReg .x21 = BitVec.ofNat 64 m :=
              (rb4 .x21).trans ((rb3 .x21 (by decide)).trans ((rb2 .x21 (by decide) (by decide)).trans ((rb1 .x21 (by decide)).trans h10_21)))
            have hstep_eq : findTop2Step curY curP mFin = (curP.1, mFin) := by
              dsimp [findTop2Step]; rw [ite_eq_right h1, ite_eq_left h2]
            rw [hstep_eq]
            refine ⟨b5, _, (((cb1.trans cb2).trans cb3).trans cb4).trans cb5, by omega, pcb5, hrealb5,
              (hslb5 SLOT_W3_I (by unfold SLOT_W3_I; decide) (by decide)).trans ((getMem_of_mem_eq hm0_b4 _).trans hI'),
              hJ5.trans hb4_21,
              fun slot hsl => (hslb5 slot (by omega) (by unfold SLOT_W3_J; omega)).trans (getMem_of_mem_eq hm0_b4 _),
              (rb5 .x29).trans h29_b4, (rb5 .x30).trans h30_b4⟩
          · have hnot2 : ¬ ((b3.getReg .x24).toNat < (b3.getReg .x22).toNat) := by
              rw [hb3_24, hb3_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (hYlt curP.2), Nat.mod_eq_of_lt (hYlt mFin)]; exact h2
            rw [ite_eq_right hnot2] at pcb4
            have hstep_eq : findTop2Step curY curP mFin = curP := by
              dsimp [findTop2Step]; rw [ite_eq_right h1, ite_eq_right h2]
            rw [hstep_eq]
            refine ⟨b4, _, ((cb1.trans cb2).trans cb3).trans cb4, by omega, pcb4, hreal.of_mem_eq hm0_b4,
              (getMem_of_mem_eq hm0_b4 _).trans hI', (getMem_of_mem_eq hm0_b4 _).trans hJ', SlotsBelowEq.of_mem_eq hm0_b4, h29_b4, h30_b4⟩
      obtain ⟨sT, bsT, hcT, hbsT, hpcT, hrealT, hIT, hJT, hslT, h29_T, h30_T⟩ := hUpd
      -- `6683..6686`: `SLOT_U := m + 1; JAL x0 SCAN_HEAD`
      obtain ⟨e1, ce1, pce1, me1, re1_21, re1⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.d17 4 (by decide) rfl) sT hpcT h29_T acc.toBkz
      obtain ⟨e2, ce2, pce2, me2, re2_21, re2⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
        (codeSlice_at_eq sl.d17 5 (by decide) rfl) e1 pce1
      have he2_21 : e2.getReg .x21 = BitVec.ofNat 64 (m + 1) := by
        rw [re2_21, re1_21, hslT SLOT_U (by unfold SLOT_U; decide), hU',
            show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      obtain ⟨e3, ce3, pce3, hreale3, hU3, hsle3, re3⟩ := ex_w3_store_slot (slot := SLOT_U) (by omega) .x21
        (by unfold SLOT_U; decide) (codeSlice_at_eq sl.d17 6 (by decide) rfl)
        e2 pce2 ((re2 .x29 (by decide)).trans ((re1 .x29 (by decide)).trans h29_T))
        (hrealT.of_mem_eq (me2.trans me1)) acc
      obtain ⟨e4, ce4, pce4, me4, re4⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DI_SCAN_HEAD; omega)
        (codeSlice_at_eq sl.d17 7 (by decide) rfl) e3 pce3
      have hsl_0_e4 : SlotsBelowEq heap 54 st e4 := fun slot hsl => by
        have hs64 : slot < 64 := by omega
        exact (getMem_of_mem_eq me4 _).trans ((hsle3 slot hs64 (by unfold SLOT_U; omega)).trans
          ((getMem_of_mem_eq (me2.trans me1) _).trans (hslT slot (by omega))))
      obtain ⟨e5, bse5, ce5, hbse5, pce5, hreale5, hI5, hJ5, hsle5, h29_5, h30_5⟩ :=
        ih (m + 1) (by omega) (findTop2Step curY curP mFin) e4 pce4
          ((re4 .x29).trans ((re3 .x29).trans ((re2 .x29 (by decide)).trans ((re1 .x29 (by decide)).trans h29_T))))
          ((hsl_0_e4 SLOT_S (by unfold SLOT_S; decide)).trans hS')
          ((getMem_of_mem_eq me4 _).trans (hU3.trans he2_21))
          ((getMem_of_mem_eq me4 _).trans ((hsle3 SLOT_W3_I (by unfold SLOT_W3_I; decide) (by decide)).trans ((getMem_of_mem_eq (me2.trans me1) _).trans hIT)))
          ((getMem_of_mem_eq me4 _).trans ((hsle3 SLOT_W3_J (by unfold SLOT_W3_J; decide) (by decide)).trans ((getMem_of_mem_eq (me2.trans me1) _).trans hJT)))
          (hreale3.of_mem_eq me4)
      have hcps_step := (((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans hcT |>.trans (((ce1.trans ce2).trans ce3).trans ce4)
      exact ⟨e5, _, hcps_step.trans ce5, by omega, pce5, hreale5, hI5, hJ5, hsl_0_e4.trans hsle5, h29_5,
        h30_5.trans ((re4 .x30).trans ((re3 .x30).trans ((re2 .x30 (by decide)).trans ((re1 .x30 (by decide)).trans h30_T))))⟩
  obtain ⟨stEnd, bsEnd, hcEnd, hbsEnd, hpcEnd, hrealEnd, hIEnd, hJEnd, hslEnd, h29_End, h30_End⟩ :=
    hScan (s - 2) 2 (by omega) initP sU2 hpcU2 ((hrU2 .x29).trans ((hrU1 .x29 (by decide)).trans h29_I))
      ((hslU2 SLOT_S (by unfold SLOT_S; decide) (by decide)).trans ((getMem_of_mem_eq hmU1 _).trans ((hslI SLOT_S (by unfold SLOT_S; decide)).trans hS)))
      (hU_init.trans (by rw [hrU1_21, MachineState.getReg_x0]; rfl))
      ((hslU2 SLOT_W3_I (by unfold SLOT_W3_I; decide) (by decide)).trans ((getMem_of_mem_eq hmU1 _).trans hI_init))
      ((hslU2 SLOT_W3_J (by unfold SLOT_W3_J; decide) (by decide)).trans ((getMem_of_mem_eq hmU1 _).trans hJ_init))
      hrealU2
  have hfold_eq : ((List.finRange s).drop 2).foldl (findTop2Step curY) initP = p :=
    (findTop2_eq_fold_from_two hs curY).symm
  rw [hfold_eq] at hIEnd hJEnd
  have hsl_0_U2 : SlotsBelowEq heap 54 s0 sU2 :=
    hslI.trans ((SlotsBelowEq.of_mem_eq hmU1).trans (fun slot hsl => hslU2 slot (by omega) (by unfold SLOT_U; omega)))
  exact ⟨stEnd, _, (((((ca1.trans ca2).trans ca3).trans ca4).trans hcI).trans (hcU1.trans hcU2)).trans hcEnd,
    by omega, hpcEnd, hrealEnd, hIEnd, hJEnd, hsl_0_U2.trans hslEnd, h29_End,
    h30_End.trans ((hrU2 .x30).trans ((hrU1 .x30 (by decide)).trans h30_I))⟩

/-! ## Section 4: AXPY Loop, Sorting-GCD While Loop, Final Swap & Master `blk38_dualInsert_at` -/

private theorem bkzSmall0_const_lt' {cfg : BkzConfig} (hcfg : cfg.valid) :
    BkzCellKind.bkzSmall.base cfg + 16 + BkzCellKind.bkzSmall.stride cfg * 0 < 2 ^ 44 := by
  have he := (BkzCell.bounds cfg ⟨.bkzSmall, 0⟩ (by change 0 < 2; omega)).2
  have hle := totalScratchBytes_le_w3Total cfg
  have hlt := w3TotalScratchBytes_lt_44 hcfg
  have hcap := BkzCellKind.bkzSmall.capacity_pos cfg
  have hstr : BkzCellKind.bkzSmall.stride cfg = 16 + 8 * BkzCellKind.bkzSmall.capacity cfg :=
    BkzCellKind.bkzSmall.stride_eq cfg
  change BkzCellKind.bkzSmall.base cfg + BkzCellKind.bkzSmall.stride cfg * 0 +
    BkzCellKind.bkzSmall.stride cfg ≤ totalScratchBytes cfg at he
  omega

/-- Row-AXPY inner loop (`6735..6845`): for `col = 0 .. k - 1`, sets
`basis[pos + i, col] := basis[pos + i, col] - q * basis[pos + j, col]`, then jumps to `IDX_W3_DI_WHILE`. -/
private theorem blk38_axpy_loop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos s q : Nat} (hstop : pos + s ≤ k) (hk : k ≤ 1024)
    (i j : Fin s) (hij : i ≠ j) (hq : q < 2 ^ 63)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (hLiveSm : live ⟨.bkzSmall, 0⟩) (hValSm : cells (.bkz ⟨.bkzSmall, 0⟩) = (q : Int))
    (Bcur : Hex.Matrix Int k k) (hB : HasBasisMat k Bcur cells)
    (hRowJ : ∀ c : Fin k, ((Bcur.row ⟨pos + j.val, by omega⟩)[c]).natAbs < 2 ^ (32 * 19))
    (hRowI : ∀ c : Fin k, ((Bcur.row ⟨pos + i.val, by omega⟩)[c]).natAbs < 2 ^ (32 * 19))
    (hRowNext : ∀ c : Fin k,
      (((Hex.Matrix.rowAdd Bcur ⟨pos + j.val, by omega⟩ ⟨pos + i.val, by omega⟩ (-(q : Int))).row
        ⟨pos + i.val, by omega⟩)[c]).natAbs < 2 ^ (32 * 19))
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_DI_AXPY_HEAD)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hK : s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hI : s0.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 i.val)
    (hJ : s0.getMem (slotAddress heap SLOT_W3_J) = BitVec.ofNat 64 j.val)
    (hR0 : s0.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 0)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs bc cells',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ 1700 * k + 10 ∧ bc ≤ 1700 * k + 10 ∧
      t.pc = pcAt IDX_W3_DI_WHILE ∧
      W3Realizes cfg t heap live w3Live cells' w3Cells words w3Words ∧
      HasBasisMat k (Hex.Matrix.rowAdd Bcur ⟨pos + j.val, by omega⟩ ⟨pos + i.val, by omega⟩ (-(q : Int))) cells' ∧
      BaseNonBasisWideEq cells cells' ∧
      (∀ c : BkzCell, cells' (.bkz c) = cells (.bkz c)) ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk38Slices cfg hw3
  let Bnext := Hex.Matrix.rowAdd Bcur ⟨pos + j.val, by omega⟩ ⟨pos + i.val, by omega⟩ (-(q : Int))
  have hSmP : (BkzCell.mk .bkzSmall 0).placed cfg := by change 0 < 2; omega
  have hw0P : (Cell.mk .wide 0).placed := wide_placed_of_lt (by decide)
  have hw1P : (Cell.mk .wide 1).placed := wide_placed_of_lt (by decide)
  have hSmCap : BkzCellKind.bkzSmall.capacity cfg = 2 := rfl
  have hBasisCap : Kind.basis.capacity = 19 := rfl
  have hWideCap : Kind.wide.capacity = 18022400 := rfl
  have hLoop : ∀ (fuel col : Nat) (hfc : col + fuel = k) (curC : AnyCell → Int) (st : State),
      st.pc = pcAt IDX_W3_DI_AXPY_HEAD →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      st.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k →
      st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos →
      st.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 i.val →
      st.getMem (slotAddress heap SLOT_W3_J) = BitVec.ofNat 64 j.val →
      st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 col →
      W3Realizes cfg st heap live w3Live curC w3Cells words w3Words →
      (∀ r c : Fin k, curC (.base ⟨.basis, 1024 * r.val + c.val⟩) =
        if r.val = pos + i.val ∧ c.val < col then (Bnext.row r)[c] else (Bcur.row r)[c]) →
      BaseNonBasisWideEq cells curC →
      (∀ c : BkzCell, curC (.bkz c) = cells (.bkz c)) →
      ∃ st' bs bc curC',
        Cps (bkzImage cfg) regions st st' bs bc ∧
        bs ≤ 1700 * fuel + 6 ∧ bc ≤ 1700 * fuel + 6 ∧
        st'.pc = pcAt IDX_W3_DI_AXPY_EXIT ∧
        W3Realizes cfg st' heap live w3Live curC' w3Cells words w3Words ∧
        HasBasisMat k Bnext curC' ∧
        BaseNonBasisWideEq cells curC' ∧
        (∀ c : BkzCell, curC' (.bkz c) = cells (.bkz c)) ∧
        SlotsBelowEq heap 54 st st' ∧
        st'.getReg .x29 = BitVec.ofNat 64 heap ∧
        st'.getReg .x30 = st.getReg .x30 := by
    intro fuel
    induction fuel with
    | zero =>
      intro col hfc curC st hpc h29' hK' hP' hI' hJ' hR' hreal hmat hnbw hbkz
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.d25 2 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_K) (by omega) .x22 (by decide) (by unfold SLOT_K; decide)
        (codeSlice_at_eq sl.d25 3 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_AXPY_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.d25 4 (by decide) rfl) (codeSlice_at_eq sl.d25 5 (by decide) rfl) t2 pc2
      have hge : ¬ ((t2.getReg .x21).toNat < (t2.getReg .x22).toNat) := by
        rw [r2 .x21 (by decide), r1_21, hR', r2_22, getMem_of_mem_eq m1 _, hK',
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ite_eq_right hge] at pc3
      have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
      refine ⟨t3, _, _, curC, (c1.trans c2).trans c3, by omega, by omega, pc3, hreal.of_mem_eq hm03,
        ?_, hnbw, hbkz, SlotsBelowEq.of_mem_eq hm03,
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29')),
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))⟩
      intro r c
      rw [hmat r c]
      by_cases hr : r = ⟨pos + i.val, by omega⟩
      · have hr' : r.val = pos + i.val := congrArg Fin.val hr
        have hc' : c.val < col := by have := c.isLt; omega
        rw [ite_eq_left ⟨hr', hc'⟩]
      · have hr' : ¬ (r.val = pos + i.val ∧ c.val < col) := fun h => hr (Fin.ext h.1)
        rw [ite_eq_right hr', Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
        dsimp only [Bnext]; rw [Hex.Matrix.getElem_rowAdd, ite_eq_right hr]
    | succ fuel ih =>
      intro col hfc curC st hpc h29' hK' hP' hI' hJ' hR' hreal hmat hnbw hbkz
      have hcol_lt : col < k := by omega
      let cFin : Fin k := ⟨col, hcol_lt⟩
      let bJ : Cell := ⟨.basis, 1024 * (pos + j.val) + col⟩
      let bI : Cell := ⟨.basis, 1024 * (pos + i.val) + col⟩
      have hbJP : bJ.placed := basis_placed_of_lt (by omega) (by omega)
      have hbIP : bI.placed := basis_placed_of_lt (by omega) (by omega)
      have hval_bJ : curC (.base bJ) = (Bcur.row ⟨pos + j.val, by omega⟩)[cFin] := by
        have h := hmat ⟨pos + j.val, by omega⟩ cFin
        have hne : pos + j.val ≠ pos + i.val := fun heq => hij (Fin.ext (by omega))
        simpa [bJ, cFin, hne] using h
      have hval_bI : curC (.base bI) = (Bcur.row ⟨pos + i.val, by omega⟩)[cFin] := by
        have h := hmat ⟨pos + i.val, by omega⟩ cFin
        simpa [bI, cFin] using h
      -- `6735..6738`: `col < k` falls through to `6739`
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.d25 2 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_K) (by omega) .x22 (by decide) (by unfold SLOT_K; decide)
        (codeSlice_at_eq sl.d25 3 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_AXPY_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.d25 4 (by decide) rfl) (codeSlice_at_eq sl.d25 5 (by decide) rfl) t2 pc2
      have hlt : (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hR', r2_22, getMem_of_mem_eq m1 _, hK',
            BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ite_eq_left hlt] at pc3
      have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
      have h29_3 : t3.getReg .x29 = BitVec.ofNat 64 heap :=
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29'))
      have h30_3 : t3.getReg .x30 = st.getReg .x30 :=
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
      -- `6739..6776`: `wide[0] := bkzSmall[0] * basis[pos + j, col]`
      obtain ⟨t4, c4, pc4, m4, r4_18, r4⟩ := ex_loadCellPtrConst (by omega) .x18 (by decide) (by decide)
        (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0 (bkzSmall0_const_lt' hcfg) sl.d26 t3 pc3 h29_3
      obtain ⟨t5, c5, pc5, m5, r5_21, r5⟩ := ex_load_slot (slot := SLOT_POS) (by omega) .x21 (by decide) (by unfold SLOT_POS; decide)
        (codeSlice_at_eq sl.d27 0 (by decide) rfl) t4 pc4 ((r4 .x29 (by decide)).trans h29_3) acc.toBkz
      obtain ⟨t6, c6, pc6, m6, r6_22, r6⟩ := ex_load_slot (slot := SLOT_W3_J) (by omega) .x22 (by decide) (by unfold SLOT_W3_J; decide)
        (codeSlice_at_eq sl.d27 1 (by decide) rfl) t5 pc5 ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h29_3)) acc.toBkz
      obtain ⟨t7, c7, pc7, m7, r7_21, r7⟩ := ex_add (by omega) .x21 .x21 .x22 (by decide)
        (codeSlice_at_eq sl.d27 2 (by decide) rfl) t6 pc6
      have h7_21 : t7.getReg .x21 = BitVec.ofNat 64 (pos + j.val) := by
        rw [r7_21, r6 .x21 (by decide), r5_21, getMem_of_mem_eq (m4.trans hm03) _, hP',
            r6_22, getMem_of_mem_eq (m5.trans (m4.trans hm03)) _, hJ', ← BitVec.ofNat_add]
      obtain ⟨t8, c8, pc8, m8, r8_23, r8⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x23 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.d27 3 (by decide) rfl) t7 pc7
        ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h29_3)))) acc.toBkz
      obtain ⟨t9, c9, pc9, m9, r9_24, r9⟩ := ex_matrixIdx (by omega) .x24 .x21 .x23 (by decide) (by decide)
        (by omega) sl.d28 t8 pc8 ((r8 .x21 (by decide)).trans h7_21)
        (r8_23.trans ((getMem_of_mem_eq (m7.trans (m6.trans (m5.trans (m4.trans hm03)))) _).trans hR'))
      have h29_9 : t9.getReg .x29 = BitVec.ofNat 64 heap :=
        (r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans
          ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h29_3)))))
      have h18_9 : t9.getReg .x18 = (BkzCell.mk .bkzSmall 0).pointer cfg heap :=
        (r9 .x18 (by decide)).trans ((r8 .x18 (by decide)).trans ((r7 .x18 (by decide)).trans
          ((r6 .x18 (by decide)).trans ((r5 .x18 (by decide)).trans r4_18))))
      obtain ⟨t10, c10, pc10, m10, r10_19, r10⟩ := ex_loadCellPtrReg (by omega) .x19 .x24
        (by decide) (by decide) (by decide) (by decide) (by decide)
        Kind.basis.base Kind.basis.stride (by decide) (by decide) sl.d29 t9 pc9 h29_9 r9_24
      obtain ⟨t11, c11, pc11, m11, r11_20, r11⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 0 (by decide) sl.d30 t10 pc10 ((r10 .x29 (by decide) (by decide)).trans h29_9)
      have hm0_11 : t11.mem = st.mem :=
        m11.trans (m10.trans (m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans hm03)))))))
      have hreal11 := hreal.of_mem_eq hm0_11
      have hlen_sm : Digit32Cell.usedLength t11 ((BkzCell.mk .bkzSmall 0).pointer cfg heap) ≤ 2 :=
        hreal11.usedLength_le_bkz ⟨.bkzSmall, 0⟩ hSmP hLiveSm (by decide) (by rw [hbkz _, hValSm]; exact_mod_cast (by omega : q < 2 ^ (32 * 2)))
      have hlen_bJ : Digit32Cell.usedLength t11 (bJ.pointer heap) ≤ 19 :=
        hreal11.usedLength_le_base bJ hbJP (by decide) (by rw [hval_bJ]; exact hRowJ cFin)
      obtain ⟨t12, bs12, bc12, hres12, hsb12, hcb12⟩ := w3_call_mul (by omega) (codeSlice_at_eq sl.d31 0 (by decide) rfl)
        t11 pc11 hreal11 acc (.bkz (.bkz ⟨.bkzSmall, 0⟩)) (.bkz (.base bJ)) (.bkz (.base ⟨.wide, 0⟩))
        hSmP hLiveSm hbJP trivial hw0P (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)) (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
        ((r11 .x18 (by decide)).trans ((r10 .x18 (by decide) (by decide)).trans h18_9))
        ((r11 .x19 (by decide)).trans r10_19) r11_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
      have h29_12 : t12.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres12.registers .x29 (Or.inl rfl)).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide) (by decide)).trans h29_9))
      have h30_12 : t12.getReg .x30 = st.getReg .x30 :=
        (hres12.registers .x30 (Or.inr rfl)).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide) (by decide)).trans
          ((r9 .x30 (by decide)).trans ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans
            ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h30_3))))))))
      -- `6777..6815`: `wide[1] := basis[pos + i, col] - wide[0]`
      obtain ⟨t13, c13, pc13, m13, r13_21, r13⟩ := ex_load_slot (slot := SLOT_POS) (by omega) .x21 (by decide) (by unfold SLOT_POS; decide)
        (codeSlice_at_eq sl.d31 1 (by decide) rfl) t12 hres12.pc h29_12 acc.toBkz
      obtain ⟨t14, c14, pc14, m14, r14_22, r14⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x22 (by decide) (by unfold SLOT_W3_I; decide)
        (codeSlice_at_eq sl.d31 2 (by decide) rfl) t13 pc13 ((r13 .x29 (by decide)).trans h29_12) acc.toBkz
      obtain ⟨t15, c15, pc15, m15, r15_21, r15⟩ := ex_add (by omega) .x21 .x21 .x22 (by decide)
        (codeSlice_at_eq sl.d31 3 (by decide) rfl) t14 pc14
      have h15_21 : t15.getReg .x21 = BitVec.ofNat 64 (pos + i.val) := by
        rw [r15_21, r14 .x21 (by decide), r13_21, hres12.controls SLOT_POS (by unfold SLOT_POS; decide), getMem_of_mem_eq hm0_11 _, hP',
            r14_22, getMem_of_mem_eq m13 _, hres12.controls SLOT_W3_I (by unfold SLOT_W3_I; decide), getMem_of_mem_eq hm0_11 _, hI', ← BitVec.ofNat_add]
      obtain ⟨t16, c16, pc16, m16, r16_23, r16⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x23 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.d31 4 (by decide) rfl) t15 pc15
        ((r15 .x29 (by decide)).trans ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans h29_12))) acc.toBkz
      obtain ⟨t17, c17, pc17, m17, r17_24, r17⟩ := ex_matrixIdx (by omega) .x24 .x21 .x23 (by decide) (by decide)
        (by omega) sl.d32 t16 pc16 ((r16 .x21 (by decide)).trans h15_21)
        (r16_23.trans ((getMem_of_mem_eq (m15.trans (m14.trans m13)) _).trans ((hres12.controls SLOT_R (by unfold SLOT_R; decide)).trans ((getMem_of_mem_eq hm0_11 _).trans hR'))))
      have hm12_17 : t17.mem = t12.mem := m17.trans (m16.trans (m15.trans (m14.trans m13)))
      have h29_17 : t17.getReg .x29 = BitVec.ofNat 64 heap :=
        (r17 .x29 (by decide)).trans ((r16 .x29 (by decide)).trans ((r15 .x29 (by decide)).trans ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans h29_12))))
      obtain ⟨t18, c18, pc18, hreal18, hT0_18, hsl18, r18⟩ := ex_w3_store_slot (slot := SLOT_TMP0) (by omega) .x24
        (by unfold SLOT_TMP0; decide) (codeSlice_at_eq sl.d33 0 (by decide) rfl) t17 pc17 h29_17
        (hres12.realizes.of_mem_eq hm12_17) acc
      obtain ⟨t19, c19, pc19, m19, r19_18, r19⟩ := ex_loadCellPtrReg (by omega) .x18 .x24
        (by decide) (by decide) (by decide) (by decide) (by decide)
        Kind.basis.base Kind.basis.stride (by decide) (by decide) sl.d34 t18 pc18 ((r18 .x29).trans h29_17) ((r18 .x24).trans r17_24)
      obtain ⟨t20, c20, pc20, m20, r20_19, r20⟩ := ex_loadCellPtrConst (by omega) .x19 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 0 (by decide) sl.d35 t19 pc19 ((r19 .x29 (by decide) (by decide)).trans ((r18 .x29).trans h29_17))
      obtain ⟨t21, c21, pc21, m21, r21_20, r21⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 1 (by decide) sl.d36 t20 pc20
        ((r20 .x29 (by decide)).trans ((r19 .x29 (by decide) (by decide)).trans ((r18 .x29).trans h29_17)))
      have hm18_21 : t21.mem = t18.mem := m21.trans (m20.trans m19)
      have hreal21 := hreal18.of_mem_eq hm18_21
      have hlen_bI : Digit32Cell.usedLength t21 (bI.pointer heap) ≤ 19 := by
        apply hreal21.usedLength_le_base bI hbIP (by decide)
        have hne : AnyCell.base bI ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp only [updateBkzCells, updateMap, hne, ↓reduceIte, hval_bI]; exact hRowI cFin
      have hlen_w0 : Digit32Cell.usedLength t21 ((Cell.mk .wide 0).pointer heap) ≤ 21 := by
        apply hreal21.usedLength_le_base ⟨.wide, 0⟩ hw0P (by decide)
        simp only [updateBkzCells, updateMap, ↓reduceIte, w3CellVal, hbkz _, hValSm, hval_bJ, Int.natAbs_mul, Int.natAbs_natCast]
        have h1 : q < 2 ^ (32 * 2) := by omega
        have h2 := Nat.mul_lt_mul'' h1 (hRowJ cFin)
        simpa only [← Nat.pow_add] using h2
      obtain ⟨t22, cy22, hres22, hcb22⟩ := w3_call_add_sub true (by omega) (codeSlice_at_eq sl.d37 0 (by decide) rfl)
        t21 pc21 hreal21 acc (.bkz (.base bI)) (.bkz (.base ⟨.wide, 0⟩)) (.bkz (.base ⟨.wide, 1⟩))
        hbIP trivial hw0P trivial hw1P (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)) (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
        ((r21 .x18 (by decide)).trans ((r20 .x18 (by decide)).trans r19_18))
        ((r21 .x19 (by decide)).trans r20_19) r21_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
      have h29_22 : t22.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres22.registers .x29 (Or.inl rfl)).trans
          ((r21 .x29 (by decide)).trans ((r20 .x29 (by decide)).trans ((r19 .x29 (by decide) (by decide)).trans ((r18 .x29).trans h29_17))))
      have h30_22 : t22.getReg .x30 = st.getReg .x30 :=
        (hres22.registers .x30 (Or.inr rfl)).trans
          ((r21 .x30 (by decide)).trans ((r20 .x30 (by decide)).trans ((r19 .x30 (by decide) (by decide)).trans ((r18 .x30).trans
            ((r17 .x30 (by decide)).trans ((r16 .x30 (by decide)).trans ((r15 .x30 (by decide)).trans ((r14 .x30 (by decide)).trans ((r13 .x30 (by decide)).trans h30_12)))))))))
      -- `6816..6844`: `basis[pos + i, col] := wide[1]`, `SLOT_R := col + 1`, `JAL AXPY_HEAD`
      obtain ⟨t23, c23, pc23, m23, r23_18, r23⟩ := ex_loadCellPtrConst (by omega) .x18 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 1 (by decide) sl.d38 t22 hres22.pc h29_22
      obtain ⟨t24, c24, pc24, m24, r24_24, r24⟩ := ex_load_slot (slot := SLOT_TMP0) (by omega) .x24 (by decide) (by unfold SLOT_TMP0; decide)
        (codeSlice_at_eq sl.d39 0 (by decide) rfl) t23 pc23 ((r23 .x29 (by decide)).trans h29_22) acc.toBkz
      have h24_24 : t24.getReg .x24 = BitVec.ofNat 64 (1024 * (pos + i.val) + col) :=
        r24_24.trans ((getMem_of_mem_eq m23 _).trans ((hres22.controls SLOT_TMP0 (by unfold SLOT_TMP0; decide)).trans
          ((getMem_of_mem_eq hm18_21 _).trans (hT0_18.trans r17_24))))
      obtain ⟨t25, c25, pc25, m25, r25_20, r25⟩ := ex_loadCellPtrReg (by omega) .x20 .x24
        (by decide) (by decide) (by decide) (by decide) (by decide)
        Kind.basis.base Kind.basis.stride (by decide) (by decide) sl.d40 t24 pc24
        ((r24 .x29 (by decide)).trans ((r23 .x29 (by decide)).trans h29_22)) h24_24
      have hm22_25 : t25.mem = t22.mem := m25.trans (m24.trans m23)
      have hreal25 := hres22.realizes.of_mem_eq hm22_25
      have hnext_val : (Bcur.row ⟨pos + i.val, by omega⟩)[cFin] - (q : Int) * (Bcur.row ⟨pos + j.val, by omega⟩)[cFin] =
          (Bnext.row ⟨pos + i.val, by omega⟩)[cFin] := by
        rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
        dsimp only [Bnext]; rw [Hex.Matrix.getElem_rowAdd, ite_eq_left rfl]; ring
      have hlen_w1 : Digit32Cell.usedLength t25 ((Cell.mk .wide 1).pointer heap) ≤ 19 := by
        apply hreal25.usedLength_le_base ⟨.wide, 1⟩ hw1P (by decide)
        have hne : AnyCell.base bI ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp only [updateBkzCells, updateMap, ↓reduceIte, w3CellVal, hne, hbkz _, hValSm, hval_bJ, hval_bI, hnext_val]
        exact hRowNext cFin
      obtain ⟨t26, hres26, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.d41 0 (by decide) rfl)
        t25 pc25 hreal25 acc (.bkz (.base ⟨.wide, 1⟩)) (.bkz (.base bI))
        hw1P trivial hbIP (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
        ((r25 .x18 (by decide) (by decide)).trans ((r24 .x18 (by decide)).trans r23_18)) r25_20 _ rfl
        (by change Digit32Cell.usedLength t25 ((Cell.mk .wide 1).pointer heap) ≤ Kind.basis.capacity; rw [show Kind.basis.capacity = 19 from rfl]; omega)
      have h29_26 : t26.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres26.registers .x29 (Or.inl rfl)).trans ((r25 .x29 (by decide) (by decide)).trans ((r24 .x29 (by decide)).trans ((r23 .x29 (by decide)).trans h29_22)))
      have h30_26 : t26.getReg .x30 = st.getReg .x30 :=
        (hres26.registers .x30 (Or.inr rfl)).trans ((r25 .x30 (by decide) (by decide)).trans ((r24 .x30 (by decide)).trans ((r23 .x30 (by decide)).trans h30_22)))
      have hsl_0_26 : ∀ slot < 64, slot ≠ SLOT_TMP0 → t26.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) :=
        fun slot hs hne => (hres26.controls slot hs).trans ((getMem_of_mem_eq hm22_25 _).trans ((hres22.controls slot hs).trans
          ((getMem_of_mem_eq hm18_21 _).trans ((hsl18 slot hs hne).trans ((getMem_of_mem_eq hm12_17 _).trans
            ((hres12.controls slot hs).trans (getMem_of_mem_eq hm0_11 _)))))))
      obtain ⟨t27, c27, pc27, m27, r27_21, r27⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.d41 1 (by decide) rfl) t26 hres26.pc h29_26 acc.toBkz
      obtain ⟨t28, c28, pc28, m28, r28_21, r28⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
        (codeSlice_at_eq sl.d41 2 (by decide) rfl) t27 pc27
      have h28_21 : t28.getReg .x21 = BitVec.ofNat 64 (col + 1) := by
        rw [r28_21, r27_21, hsl_0_26 SLOT_R (by unfold SLOT_R; decide) (by decide), hR',
            show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      obtain ⟨t29, c29, pc29, hreal29, hR29, hsl29, r29⟩ := ex_w3_store_slot (slot := SLOT_R) (by omega) .x21
        (by unfold SLOT_R; decide) (codeSlice_at_eq sl.d41 3 (by decide) rfl) t28 pc28
        ((r28 .x29 (by decide)).trans ((r27 .x29 (by decide)).trans h29_26)) (hres26.realizes.of_mem_eq (m28.trans m27)) acc
      obtain ⟨t30, c30, pc30, m30, r30⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DI_AXPY_HEAD; omega)
        (codeSlice_at_eq sl.d41 4 (by decide) rfl) t29 pc29
      have hsl_0_30 : ∀ slot < 64, slot ≠ SLOT_R → slot ≠ SLOT_TMP0 →
          t30.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hs h1 h2 =>
        (getMem_of_mem_eq m30 _).trans ((hsl29 slot hs h1).trans ((getMem_of_mem_eq (m28.trans m27) _).trans (hsl_0_26 slot hs h2)))
      -- Match updated cells map to `hmat` at `col + 1`
      let cm0 := updateBkzCells curC (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal curC w3Cells (.bkz (.bkz ⟨.bkzSmall, 0⟩)) * w3CellVal curC w3Cells (.bkz (.base bJ)))
      let cm1 := updateBkzCells cm0 (.bkz (.base ⟨.wide, 1⟩)) (w3CellVal cm0 w3Cells (.bkz (.base bI)) - w3CellVal cm0 w3Cells (.bkz (.base ⟨.wide, 0⟩)))
      let curC1 := updateBkzCells cm1 (.bkz (.base bI)) (w3CellVal cm1 w3Cells (.bkz (.base ⟨.wide, 1⟩)))
      have hmat1 : ∀ r c : Fin k, curC1 (.base ⟨.basis, 1024 * r.val + c.val⟩) =
          if r.val = pos + i.val ∧ c.val < col + 1 then (Bnext.row r)[c] else (Bcur.row r)[c] := by
        intro r c
        by_cases hrc : r.val = pos + i.val ∧ c.val = col
        · have heq : (AnyCell.base ⟨.basis, 1024 * r.val + c.val⟩) = .base bI := by
            congr 1; dsimp [bI]; rw [hrc.1, hrc.2]
          have hne_w0 : AnyCell.base bI ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
          rw [heq]; simp only [curC1, cm1, cm0, updateBkzCells, updateMap, ↓reduceIte, w3CellVal, hne_w0, hbkz _, hValSm, hval_bJ, hval_bI, hnext_val]
          rw [ite_eq_left ⟨hrc.1, by omega⟩]
          have hr' : (⟨pos + i.val, by omega⟩ : Fin k) = r := Fin.ext hrc.1.symm
          have hc' : cFin = c := Fin.ext hrc.2.symm
          rw [hr']; exact congrArg (fun x : Fin k => (Bnext.row r)[x]) hc'
        · have hneI : (AnyCell.base ⟨.basis, 1024 * r.val + c.val⟩) ≠ .base bI := by
            intro h; injection h with h'; injection h' with _ hidx
            exact hrc (nu_idx_inj (by omega) (by omega) hidx)
          have hne0 : (AnyCell.base ⟨.basis, 1024 * r.val + c.val⟩) ≠ .base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
          have hne1 : (AnyCell.base ⟨.basis, 1024 * r.val + c.val⟩) ≠ .base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
          simp only [curC1, cm1, cm0, updateBkzCells, updateMap, hneI, hne0, hne1, ↓reduceIte]
          rw [hmat r c]
          by_cases h1 : r.val = pos + i.val ∧ c.val < col
          · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
          · rw [ite_eq_right h1, ite_eq_right (by intro h2; exact h1 ⟨h2.1, by omega⟩)]
      have hnbw1 : BaseNonBasisWideEq cells curC1 := hnbw.trans fun c hnb hnw => by
        have h1 : AnyCell.base c ≠ AnyCell.base bI := fun h => hnb (congrArg Cell.kind (AnyCell.base.inj h))
        have h2 : AnyCell.base c ≠ AnyCell.base ⟨.wide, 1⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
        have h3 : AnyCell.base c ≠ AnyCell.base ⟨.wide, 0⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
        simp only [curC1, cm1, cm0, updateBkzCells, updateMap, h1, h2, h3, ↓reduceIte]
      have hbkz1 : ∀ c : BkzCell, curC1 (.bkz c) = cells (.bkz c) := fun c => by
        have h1 : AnyCell.bkz c ≠ AnyCell.base bI := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h2 : AnyCell.bkz c ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h3 : AnyCell.bkz c ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp only [curC1, cm1, cm0, updateBkzCells, updateMap, h1, h2, h3, ↓reduceIte]; exact hbkz c
      obtain ⟨t31, bs31, bc31, curC2, c31, hbs31, hbc31, pc31, hreal31, hmat31, hnbw31, hbkz31, hsl31, h29_31, h30_31⟩ :=
        ih (col + 1) (by omega) curC1 t30 pc30
          ((r30 .x29).trans ((r29 .x29).trans ((r28 .x29 (by decide)).trans ((r27 .x29 (by decide)).trans h29_26))))
          ((hsl_0_30 SLOT_K (by unfold SLOT_K; decide) (by decide) (by decide)).trans hK')
          ((hsl_0_30 SLOT_POS (by unfold SLOT_POS; decide) (by decide) (by decide)).trans hP')
          ((hsl_0_30 SLOT_W3_I (by unfold SLOT_W3_I; decide) (by decide) (by decide)).trans hI')
          ((hsl_0_30 SLOT_W3_J (by unfold SLOT_W3_J; decide) (by decide) (by decide)).trans hJ')
          ((getMem_of_mem_eq m30 _).trans (hR29.trans h28_21)) (hreal29.of_mem_eq m30) hmat1 hnbw1 hbkz1
      dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hsb12 hcb12 hcb22
      have hmul_b : bs12 ≤ 14 * 2 * 19 + 21 * 2 + 11 * 19 + 18 ∧ bc12 ≤ 14 * 2 * 19 + 21 * 2 + 11 * 19 + 18 := by
        have h1 : 14 * Digit32Cell.usedLength t11 ((BkzCell.mk .bkzSmall 0).pointer cfg heap) *
            Digit32Cell.usedLength t11 (bJ.pointer heap) ≤ 14 * 2 * 19 := by
          rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul hlen_sm hlen_bJ)
        omega
      have hcps_step := ((((((((((((((((((((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans hres12.execution).trans c13).trans c14).trans c15).trans c16).trans c17).trans c18).trans c19).trans c20).trans c21).trans hres22.execution).trans c23).trans c24).trans c25).trans hres26.execution).trans c27).trans c28).trans c29).trans c30
      dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hcps_step
      have hsl_step : SlotsBelowEq heap 54 st t30 := fun slot hsl => hsl_0_30 slot (by omega) (by unfold SLOT_R; omega) (by unfold SLOT_TMP0; omega)
      exact ⟨t31, _, _, curC2, hcps_step.trans c31, by omega, by omega, pc31, hreal31, hmat31, hnbw31, hbkz31,
        hsl_step.trans hsl31, h29_31,
        h30_31.trans ((r30 .x30).trans ((r29 .x30).trans ((r28 .x30 (by decide)).trans ((r27 .x30 (by decide)).trans h30_26))))⟩
  obtain ⟨st1, bs1, bc1, cells1, hc1, hbs1, hbc1, hpc1, hreal1, hmat1, hnbw1, hbkz1, hsl1, h29_1, h30_1⟩ :=
    hLoop k 0 (by omega) cells s0 hpc0 h29 hK hPos hI hJ hR0 hreal0
      (fun r c => by rw [ite_eq_right (by omega)]; exact hB r c)
      (BaseNonBasisWideEq.refl cells) (fun _ => rfl)
  obtain ⟨st2, hc2, hpc2, hm2, hr2⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DI_WHILE; omega)
    (codeSlice_at_eq sl.d41 5 (by decide) rfl) st1 hpc1
  exact ⟨st2, _, _, cells1, hc1.trans hc2, by omega, by omega, hpc2, hreal1.of_mem_eq hm2, hmat1, hnbw1, hbkz1,
    hsl1.trans (SlotsBelowEq.of_mem_eq hm2), (hr2 .x29).trans h29_1, (hr2 .x30).trans h30_1⟩

/-- Phase 2 (`6614..6846`) of `blk38_dualInsert`: Sorting-GCD loop matching `dualInsertLoop` bit-for-bit! -/
private theorem blk38_while_loop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos s Z Bcap R : Nat} (hs : 2 ≤ s) (hstop : pos + s ≤ k) (hk : k ≤ 1024)
    (hsD : s ≤ dualNuDim cfg) (hZ : Z < 2 ^ 63) (hRpos : 0 < R) (hcap : max 1 Bcap * R ≤ 2 ^ (32 * 19))
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (B0 : Hex.Matrix Int k k) (hB0 : ∀ r c : Fin k, ((B0.row r)[c]).natAbs < R) :
    ∀ (fuel : Nat) (Bcur : Hex.Matrix Int k k) (curY : Fin s → Nat)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word) (s0 : State),
      DualEntryInv pos hstop B0 Z Bcap Bcur curY →
      bitPot curY ≤ fuel →
      s0.pc = pcAt IDX_W3_DI_WHILE →
      s0.getReg .x29 = BitVec.ofNat 64 heap →
      s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k →
      s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos →
      s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s →
      W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words →
      HasBasisMat k Bcur cells →
      (∀ u : Fin s, w3Words ⟨.w3DualY, u.val⟩ = BitVec.ofNat 64 (curY u)) →
      let res := dualInsertLoop pos hs hstop fuel Bcur curY
      ∃ t bs bc live' cells' words' w3Words',
        Cps (bkzImage cfg) regions s0 t bs bc ∧
        bs ≤ fuel * (1700 * k + 55 * s + 120) + 55 * s + 45 ∧
        bc ≤ fuel * (1700 * k + 55 * s + 120) + 55 * s + 45 ∧
        t.pc = pcAt IDX_W3_DI_SWAP_LAST ∧
        W3Realizes cfg t heap live' w3Live cells' w3Cells words' w3Words' ∧
        (∀ c, live c → live' c) ∧
        HasBasisMat k res.1 cells' ∧
        DualEntryInv pos hstop B0 Z Bcap res.1 res.2 ∧
        BaseNonBasisWideEq cells cells' ∧
        (∀ c : BkzCell, c ≠ ⟨.bkzSmall, 0⟩ → cells' (.bkz c) = cells (.bkz c)) ∧
        (∀ w : BkzWord, w ≠ ⟨.bkzScalarTmp, 0⟩ → words' w = words w) ∧
        (∀ w : W3Word, w.kind ≠ .w3DualY → w3Words' w = w3Words w) ∧
        t.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 (findTop2 hs res.2).1.val ∧
        SlotsBelowEq heap 54 s0 t ∧
        t.getReg .x29 = BitVec.ofNat 64 heap ∧
        t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk38Slices cfg hw3
  have hSmP : (BkzCell.mk .bkzSmall 0).placed cfg := by change 0 < 2; omega
  have hScP : (BkzWord.mk .bkzScalarTmp 0).placed cfg := by change 0 < 2; omega
  intro fuel
  induction fuel with
  | zero =>
    intro Bcur curY _ _ _ _ _ _ _ hinv hpot
    obtain ⟨u0, hu0⟩ := hinv.hnz
    have hge : 1 ≤ bitPot curY := by
      unfold bitPot
      have h1 : 1 ≤ (if curY u0 = 0 then 0 else Nat.log2 (curY u0) + 1) := by
        rw [ite_eq_right (Nat.ne_of_gt hu0)]; omega
      exact h1.trans (Finset.single_le_sum (f := fun u : Fin s => if curY u = 0 then 0 else Nat.log2 (curY u) + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u0))
    omega
  | succ fuel ih =>
    intro Bcur curY live w3Live cells w3Cells words w3Words s0 hinv hpot hpc0 h29 hK hPos hS hreal0 hB hYMem
    simp only [dualInsertLoop]
    set p := findTop2 hs curY
    have ⟨hij, hle, _⟩ := findTop2_spec hs curY
    change p.1 ≠ p.2 at hij
    change curY p.2 ≤ curY p.1 at hle
    have hYlt : ∀ u : Fin s, curY u < 2 ^ 64 := fun u => lt_of_le_of_lt (hinv.hY_le u) (by omega)
    -- Step 1 (`6614..6687`): `blk38_findTop2_at`
    obtain ⟨s1, bs1, hc1, hbs1, hpc1, hreal1, hI1, hJ1, hsl1, h29_1, h30_1⟩ :=
      blk38_findTop2_at hs hcfg hw3 hsD (by omega) acc curY hYlt hYMem s0 hpc0 h29 hS hreal0
    -- `6687..6700`: load `x24 = curY p.2`, branch if `0` to `IDX_W3_DI_SWAP_LAST`
    obtain ⟨s2, hc2, hpc2, hm2, hr2_22, hr2⟩ := ex_load_slot (slot := SLOT_W3_J) (by omega) .x22 (by decide) (by unfold SLOT_W3_J; decide)
      (codeSlice_at_eq sl.d17 8 (by decide) rfl) s1 hpc1 h29_1 acc.toBkz
    obtain ⟨s3, hc3, hpc3, hm3, hr3_19, hr3⟩ := ex_loadWordAddrReg (by omega) .x19 .x22
      (by decide) (by decide) (by decide) (by decide)
      (W3WordKind.w3DualY.base cfg) (w3DualY_base_lt hcfg) (by have := p.2.isLt; omega)
      sl.d18 s2 hpc2 ((hr2 .x29 (by decide)).trans h29_1) (hr2_22.trans hJ1)
    obtain ⟨s4, hc4, hpc4, hm4, hr4_24, hr4⟩ := ex_w3_load_word (by omega) .x24 .x19 (by decide)
      (codeSlice_at_eq sl.d19 0 (by decide) rfl) s3 hpc3 (hreal1.of_mem_eq (hm3.trans hm2))
      acc ⟨.w3DualY, p.2.val⟩ (w3DualY_placed (by have := p.2.isLt; omega)) hr3_19
    obtain ⟨s5, bs5, hc5, hbs5, hpc5, hm5, hr5⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_DI_SWAP_LAST; omega)
      .x24 .x0 (codeSlice_at_eq sl.d19 1 (by decide) rfl) (codeSlice_at_eq sl.d19 2 (by decide) rfl) s4 hpc4
    have hm1_5 : s5.mem = s1.mem := hm5.trans (hm4.trans (hm3.trans hm2))
    have h29_5 : s5.getReg .x29 = BitVec.ofNat 64 heap :=
      (hr5 .x29).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide) (by decide)).trans ((hr2 .x29 (by decide)).trans h29_1)))
    have h30_5 : s5.getReg .x30 = s0.getReg .x30 :=
      (hr5 .x30).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30 (by decide) (by decide)).trans ((hr2 .x30 (by decide)).trans h30_1)))
    have h4_24 : s4.getReg .x24 = BitVec.ofNat 64 (curY p.2) := hr4_24.trans (hYMem p.2)
    by_cases hj0 : curY p.2 = 0
    · simp only [hj0, ↓reduceIte]
      have heq0 : ¬ (s4.getReg .x24 ≠ s4.getReg .x0) := by
        rw [h4_24, hj0, MachineState.getReg_x0]; decide
      rw [ite_eq_right heq0] at hpc5
      exact ⟨s5, _, _, live, cells, words, w3Words,
        ((((hc1.trans hc2).trans hc3).trans hc4).trans hc5), by omega, by omega, hpc5,
        hreal1.of_mem_eq hm1_5, fun _ h => h, hB, hinv, BaseNonBasisWideEq.refl cells,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        (getMem_of_mem_eq hm1_5 _).trans hI1, hsl1.trans (SlotsBelowEq.of_mem_eq hm1_5), h29_5, h30_5⟩
    · simp only [hj0, ↓reduceIte]
      have hne0 : s4.getReg .x24 ≠ s4.getReg .x0 := by
        rw [h4_24, MachineState.getReg_x0]
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hYlt p.2)] at this; exact hj0 this
      rw [ite_eq_left hne0] at hpc5
      have h5_24 : s5.getReg .x24 = BitVec.ofNat 64 (curY p.2) := (hr5 .x24).trans h4_24
      -- `6701..6734`: `q = curY i / curY j`, `r = curY i % curY j`, `w3DualY[i] := r`, `bkzSmall[0] := q`, `SLOT_R := 0`
      obtain ⟨s6, hc6, hpc6, hm6, hr6_21, hr6⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x21 (by decide) (by unfold SLOT_W3_I; decide)
        (codeSlice_at_eq sl.d19 3 (by decide) rfl) s5 hpc5 h29_5 acc.toBkz
      obtain ⟨s7, hc7, hpc7, hm7, hr7_18, hr7⟩ := ex_loadWordAddrReg (by omega) .x18 .x21
        (by decide) (by decide) (by decide) (by decide)
        (W3WordKind.w3DualY.base cfg) (w3DualY_base_lt hcfg) (by have := p.1.isLt; omega)
        sl.d20 s6 hpc6 ((hr6 .x29 (by decide)).trans h29_5) (hr6_21.trans ((getMem_of_mem_eq hm1_5 _).trans hI1))
      obtain ⟨s8, hc8, hpc8, hm8, hr8_23, hr8⟩ := ex_w3_load_word (by omega) .x23 .x18 (by decide)
        (codeSlice_at_eq sl.d21 0 (by decide) rfl) s7 hpc7 (hreal1.of_mem_eq (hm7.trans (hm6.trans hm1_5)))
        acc ⟨.w3DualY, p.1.val⟩ (w3DualY_placed (by have := p.1.isLt; omega)) hr7_18
      have h8_23 : s8.getReg .x23 = BitVec.ofNat 64 (curY p.1) := hr8_23.trans (hYMem p.1)
      have h8_24 : s8.getReg .x24 = BitVec.ofNat 64 (curY p.2) :=
        (hr8 .x24 (by decide)).trans ((hr7 .x24 (by decide) (by decide)).trans ((hr6 .x24 (by decide)).trans h5_24))
      have h8_24_ne : s8.getReg .x24 ≠ 0 := by rw [h8_24]; simpa [h4_24, MachineState.getReg_x0] using hne0
      obtain ⟨s9, hc9, hpc9, hm9, hr9_25, hr9⟩ := ex_divu (by omega) .x25 .x23 .x24 (by decide)
        (codeSlice_at_eq sl.d21 1 (by decide) rfl) s8 hpc8 h8_24_ne
      let q := curY p.1 / curY p.2
      let rem := curY p.1 % curY p.2
      have h9_25 : s9.getReg .x25 = BitVec.ofNat 64 q := by
        rw [hr9_25, h8_23, h8_24, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (hYlt p.1), Nat.mod_eq_of_lt (hYlt p.2)]
      obtain ⟨s10, hc10, hpc10, hm10, hr10_26, hr10⟩ := ex_remu (by omega) .x26 .x23 .x24 (by decide)
        (codeSlice_at_eq sl.d21 2 (by decide) rfl) s9 hpc9 (by rw [hr9 .x24 (by decide)]; exact h8_24_ne)
      have h10_26 : s10.getReg .x26 = BitVec.ofNat 64 rem := by
        rw [hr10_26, hr9 .x23 (by decide), hr9 .x24 (by decide), h8_23, h8_24, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (hYlt p.1), Nat.mod_eq_of_lt (hYlt p.2)]
      have hm1_10 : s10.mem = s1.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm1_5))))
      have h10_18 : s10.getReg .x18 = (W3Word.mk .w3DualY p.1.val).address cfg heap :=
        (hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans hr7_18))
      obtain ⟨s11, hc11, hpc11, hreal11, hctrl11, hr11⟩ := ex_w3_store_word (by omega) .x18 .x26
        (codeSlice_at_eq sl.d21 3 (by decide) rfl) s10 hpc10 (hreal1.of_mem_eq hm1_10)
        acc ⟨.w3DualY, p.1.val⟩ (w3DualY_placed (by have := p.1.isLt; omega)) h10_18
      rw [h10_26] at hreal11
      have h29_11 : s11.getReg .x29 = BitVec.ofNat 64 heap :=
        (hr11 .x29).trans ((hr10 .x29 (by decide)).trans ((hr9 .x29 (by decide)).trans
          ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide) (by decide)).trans ((hr6 .x29 (by decide)).trans h29_5)))))
      have h30_11 : s11.getReg .x30 = s0.getReg .x30 :=
        (hr11 .x30).trans ((hr10 .x30 (by decide)).trans ((hr9 .x30 (by decide)).trans
          ((hr8 .x30 (by decide)).trans ((hr7 .x30 (by decide) (by decide)).trans ((hr6 .x30 (by decide)).trans h30_5)))))
      have h11_25 : s11.getReg .x25 = BitVec.ofNat 64 q := (hr11 .x25).trans ((hr10 .x25 (by decide)).trans h9_25)
      -- Store `q` into `bkzScalarTmp[0]`, call `LEAF_INPUT_WORD` into `bkzSmall[0]`
      obtain ⟨s12, hc12, hpc12, hm12, hr12_18, hr12⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
        (BkzWordKind.bkzScalarTmp.base cfg) 0 (bkzScalarTmp_addr_lt hcfg) sl.d22 s11 hpc11 h29_11
      obtain ⟨s13, hc13, hpc13, hreal13, hctrl13, hr13⟩ := ex_w3_store_bkzWord (by omega) .x18 .x25
        (codeSlice_at_eq sl.d23 0 (by decide) rfl) s12 hpc12 (hreal11.of_mem_eq hm12) acc ⟨.bkzScalarTmp, 0⟩ hScP hr12_18
      have h12_25 : s12.getReg .x25 = BitVec.ofNat 64 q := (hr12 .x25 (by decide)).trans h11_25
      rw [h12_25] at hreal13
      obtain ⟨s14, hc14, hpc14, hm14, hr14_20, hr14⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
        (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0 (bkzSmall0_const_lt' hcfg) sl.d24 s13 hpc13
        ((hr13 .x29).trans ((hr12 .x29 (by decide)).trans h29_11))
      obtain ⟨s15, hres15⟩ := w3_call_input_word (by omega) (codeSlice_at_eq sl.d25 0 (by decide) rfl)
        s14 hpc14 (hreal13.of_mem_eq hm14) acc ⟨.bkzScalarTmp, 0⟩ hScP (.bkz ⟨.bkzSmall, 0⟩) hSmP (by change 2 ≤ 2; omega)
        ((hr14 .x18 (by decide)).trans ((hr13 .x18).trans hr12_18)) hr14_20
      have h29_15 : s15.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres15.registers .x29 (Or.inl rfl)).trans ((hr14 .x29 (by decide)).trans ((hr13 .x29).trans ((hr12 .x29 (by decide)).trans h29_11)))
      have h30_15 : s15.getReg .x30 = s0.getReg .x30 :=
        (hres15.registers .x30 (Or.inr rfl)).trans ((hr14 .x30 (by decide)).trans ((hr13 .x30).trans ((hr12 .x30 (by decide)).trans h30_11)))
      obtain ⟨s16, hc16, hpc16, hreal16, hR16, hsl16, hr16⟩ := ex_w3_store_slot (slot := SLOT_R) (by omega) .x0
        (by unfold SLOT_R; decide) (codeSlice_at_eq sl.d25 1 (by decide) rfl) s15 hres15.pc h29_15 hres15.realizes acc
      have hsl_1_16 : ∀ slot < 64, slot ≠ SLOT_R → s16.getMem (slotAddress heap slot) = s1.getMem (slotAddress heap slot) :=
        fun slot hs64 hne => (hsl16 slot hs64 hne).trans ((hres15.controls slot hs64).trans ((getMem_of_mem_eq hm14 _).trans
          ((hctrl13 slot hs64).trans ((getMem_of_mem_eq hm12 _).trans ((hctrl11 slot hs64).trans (getMem_of_mem_eq hm1_10 _))))))
      have hq_lt : q < 2 ^ 63 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (hinv.hY_le p.1) hZ)
      have htoInt_q : (BitVec.ofNat 64 q).toInt = (q : Int) := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left (by omega)]
      have hSmVal : updateMap cells (.bkz ⟨.bkzSmall, 0⟩) (updateMap words ⟨.bkzScalarTmp, 0⟩ (BitVec.ofNat 64 q) ⟨.bkzScalarTmp, 0⟩).toInt
          (.bkz ⟨.bkzSmall, 0⟩) = (q : Int) := by
        simp only [updateMap, ↓reduceIte, htoInt_q]
      -- Apply `DualEntryInv.step` to bound `Bcur'` entries `< 2^(32*19)`!
      let curY' : Fin s → Nat := Function.update curY p.1 rem
      let Bcur' : Hex.Matrix Int k k := Hex.Matrix.rowAdd Bcur ⟨pos + p.2.val, by omega⟩ ⟨pos + p.1.val, by omega⟩ (-(q : Int))
      have hstep_eq : dualInsertStep pos hs hstop Bcur curY = (Bcur', curY') := by
        unfold dualInsertStep; change (if curY p.2 = 0 then (Bcur, curY) else (Bcur', curY')) = (Bcur', curY')
        rw [ite_eq_right hj0]
      have hinv' : DualEntryInv pos hstop B0 Z Bcap Bcur' curY' := by
        have h := hinv.step (hs := hs) hj0; rwa [hstep_eq] at h
      -- Run `blk38_axpy_loop_at`!
      obtain ⟨s17, bs17, bc17, cells17, hc17, hbs17, hbc17, hpc17, hreal17, hB17, hnbw17, hbkz17, hsl17, h29_17, h30_17⟩ :=
        blk38_axpy_loop_at hstop hk p.1 p.2 hij hq_lt hcfg hw3 acc (Or.inr rfl) hSmVal Bcur
          (fun r c => by
            have hne : AnyCell.base ⟨.basis, 1024 * r.val + c.val⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
            simp only [updateMap, hne, ↓reduceIte]; exact hB r c)
          (hinv.entry_natAbs_lt hB0 hcap hRpos p.2)
          (hinv.entry_natAbs_lt hB0 hcap hRpos p.1)
          (hinv'.entry_natAbs_lt hB0 hcap hRpos p.1)
          s16 hpc16 ((hr16 .x29).trans h29_15)
          ((hsl_1_16 SLOT_K (by unfold SLOT_K; decide) (by decide)).trans ((hsl1 SLOT_K (by unfold SLOT_K; decide)).trans hK))
          ((hsl_1_16 SLOT_POS (by unfold SLOT_POS; decide) (by decide)).trans ((hsl1 SLOT_POS (by unfold SLOT_POS; decide)).trans hPos))
          ((hsl_1_16 SLOT_W3_I (by unfold SLOT_W3_I; decide) (by decide)).trans hI1)
          ((hsl_1_16 SLOT_W3_J (by unfold SLOT_W3_J; decide) (by decide)).trans hJ1)
          (hR16.trans (MachineState.getReg_x0 s15)) hreal16
      have hpot' : bitPot curY' ≤ fuel := by
        have hlt := bitPot_step_lt hs curY hj0
        dsimp only [curY', rem, p] at hlt ⊢; omega
      have hsl_1_16_54 : SlotsBelowEq heap 54 s1 s16 := fun slot hsl => hsl_1_16 slot (by omega) (by unfold SLOT_R; omega)
      have hsl_0_17 : SlotsBelowEq heap 54 s0 s17 :=
        (hsl1.trans hsl_1_16_54).trans hsl17
      have hYMem' : ∀ u : Fin s, updateMap w3Words ⟨.w3DualY, p.1.val⟩ (BitVec.ofNat 64 rem) ⟨.w3DualY, u.val⟩ = BitVec.ofNat 64 (curY' u) := by
        intro u
        by_cases hu : u = p.1
        · subst hu; simp [curY', updateMap, Function.update_self]
        · have hne : (W3Word.mk .w3DualY u.val) ≠ ⟨.w3DualY, p.1.val⟩ := fun h => hu (Fin.ext (by injection h))
          simp [curY', updateMap, hne, Function.update_of_ne hu, hYMem u]
      -- Invoke `ih` on `(Bcur', curY')` with `fuel`!
      rw [hstep_eq]
      obtain ⟨sEnd, bsEnd, bcEnd, liveEnd, cellsEnd, wordsEnd, w3WordsEnd, hcEnd, hbsEnd, hbcEnd, hpcEnd,
          hrealEnd, hlmEnd, hBEnd, hinvEnd, hnbwEnd, hbkzEnd, hwEnd, hw3End, hIEnd, hslEnd, h29_End, h30_End⟩ :=
        ih Bcur' curY' (addLive live (.bkz ⟨.bkzSmall, 0⟩)) w3Live cells17 w3Cells
          (updateMap words ⟨.bkzScalarTmp, 0⟩ (BitVec.ofNat 64 q))
          (updateMap w3Words ⟨.w3DualY, p.1.val⟩ (BitVec.ofNat 64 rem))
          s17 hinv' hpot' hpc17 h29_17
          ((hsl_0_17 SLOT_K (by unfold SLOT_K; decide)).trans hK)
          ((hsl_0_17 SLOT_POS (by unfold SLOT_POS; decide)).trans hPos)
          ((hsl_0_17 SLOT_S (by unfold SLOT_S; decide)).trans hS)
          hreal17 hB17 hYMem'
      have hcps_step := (((((((((((((((hc1.trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9).trans hc10).trans hc11).trans hc12).trans hc13).trans hc14).trans hres15.execution).trans hc16).trans hc17
      have hfuel_w : (fuel + 1) * (1700 * k + 55 * s + 120) = fuel * (1700 * k + 55 * s + 120) + (1700 * k + 55 * s + 120) := by ring
      have hnbw_sm : BaseNonBasisWideEq cells (updateMap cells (.bkz ⟨.bkzSmall, 0⟩)
          (updateMap words ⟨.bkzScalarTmp, 0⟩ (BitVec.ofNat 64 q) ⟨.bkzScalarTmp, 0⟩).toInt) := fun c _ _ => by
        have hne : AnyCell.base c ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; cases h
        simp [updateMap, hne]
      refine ⟨sEnd, _, _, liveEnd, cellsEnd, wordsEnd, w3WordsEnd, hcps_step.trans hcEnd,
        by omega, by omega, hpcEnd, hrealEnd, fun c hl => hlmEnd c (Or.inl hl), hBEnd, hinvEnd,
        hnbw_sm.trans (hnbw17.trans hnbwEnd), ?_, ?_, ?_, hIEnd, hsl_0_17.trans hslEnd, h29_End, h30_End.trans (h30_17.trans ((hr16 .x30).trans h30_15))⟩
      · intro c hne
        have h1 : AnyCell.bkz c ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := fun h => hne (AnyCell.bkz.inj h)
        exact (hbkzEnd c hne).trans ((hbkz17 c).trans (by simp [updateMap, h1]))
      · intro w hne
        exact (hwEnd w hne).trans (by simp [updateMap, hne])
      · intro w hne
        have h1 : w ≠ ⟨.w3DualY, p.1.val⟩ := fun h => hne (congrArg W3Word.kind h)
        exact (hw3End w hne).trans (by simp [updateMap, h1])

/-- Phase 3 (`6846..6956`) of `blk38_dualInsert`: swaps row `pos + i` with row `pos + (s - 1)`
if `i.val ≠ s - 1`, then jumps to `IDX_W3_AFTER_INSERT`. -/
private theorem blk38_swap_last_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos s : Nat} (hs : 2 ≤ s) (hstop : pos + s ≤ k) (hk : k ≤ 1024)
    (i : Fin s)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hw3 : cfg.w3Mode = true)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (B1 : Hex.Matrix Int k k) (hB1 : HasBasisMat k B1 cells)
    (hRowI : ∀ c : Fin k, ((B1.row ⟨pos + i.val, by omega⟩)[c]).natAbs < 2 ^ (32 * 19))
    (hRowLast : ∀ c : Fin k, ((B1.row ⟨pos + (s - 1), by omega⟩)[c]).natAbs < 2 ^ (32 * 19))
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_DI_SWAP_LAST)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hK : s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s)
    (hI : s0.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 i.val)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let Bout := if i.val = s - 1 then B1
      else Hex.Matrix.rowSwap B1 ⟨pos + i.val, by omega⟩ ⟨pos + (s - 1), by omega⟩
    ∃ t bs bc cells',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ 520 * k + 20 ∧ bc ≤ 520 * k + 20 ∧
      t.pc = pcAt IDX_W3_AFTER_INSERT ∧
      W3Realizes cfg t heap live w3Live cells' w3Cells words w3Words ∧
      HasBasisMat k Bout cells' ∧
      BaseNonBasisWideEq cells cells' ∧
      (∀ c : BkzCell, cells' (.bkz c) = cells (.bkz c)) ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 := by
  intro Bout
  let sl := blk38Slices cfg hw3
  have hw0P : (Cell.mk .wide 0).placed := wide_placed_of_lt (by decide)
  have hBasisCap : Kind.basis.capacity = 19 := rfl
  have hWideCap : Kind.wide.capacity = 18022400 := rfl
  -- `6846..6850`: compare `i` with `s - 1`
  obtain ⟨a1, ca1, pca1, ma1, ra1_21, ra1⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x21 (by decide) (by unfold SLOT_W3_I; decide)
    (codeSlice_at_eq sl.d41 6 (by decide) rfl) s0 hpc0 h29 acc.toBkz
  obtain ⟨a2, ca2, pca2, ma2, ra2_22, ra2⟩ := ex_load_slot (slot := SLOT_S) (by omega) .x22 (by decide) (by unfold SLOT_S; decide)
    (codeSlice_at_eq sl.d41 7 (by decide) rfl) a1 pca1 ((ra1 .x29 (by decide)).trans h29) acc.toBkz
  obtain ⟨a3, ca3, pca3, ma3, ra3_22, ra3⟩ := ex_addi (by omega) .x22 .x22 (by decide) (-1)
    (codeSlice_at_eq sl.d41 8 (by decide) rfl) a2 pca2
  have ha3_22 : a3.getReg .x22 = BitVec.ofNat 64 (s - 1) := by
    rw [ra3_22, ra2_22, getMem_of_mem_eq ma1 _, hS]
    exact bv64_add_neg1 (by omega) (by omega)
  have ha3_21 : a3.getReg .x21 = BitVec.ofNat 64 i.val :=
    (ra3 .x21 (by decide)).trans ((ra2 .x21 (by decide)).trans (ra1_21.trans hI))
  obtain ⟨a4, bsa4, ca4, hbsa4, pca4, ma4, ra4⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_DI_DONE; omega)
    .x21 .x22 (codeSlice_at_eq sl.d41 9 (by decide) rfl) (codeSlice_at_eq sl.d41 10 (by decide) rfl) a3 pca3
  have hm0_a4 : a4.mem = s0.mem := ma4.trans (ma3.trans (ma2.trans ma1))
  have h29_a4 : a4.getReg .x29 = BitVec.ofNat 64 heap :=
    (ra4 .x29).trans ((ra3 .x29 (by decide)).trans ((ra2 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans h29)))
  have h30_a4 : a4.getReg .x30 = s0.getReg .x30 :=
    (ra4 .x30).trans ((ra3 .x30 (by decide)).trans ((ra2 .x30 (by decide)).trans (ra1 .x30 (by decide))))
  by_cases hi : i.val = s - 1
  · have heq : ¬ (a3.getReg .x21 ≠ a3.getReg .x22) := by rw [ha3_21, ha3_22, hi]; simp
    rw [ite_eq_right heq] at pca4
    obtain ⟨a5, ca5, pca5, ma5, ra5⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_AFTER_INSERT; omega)
      (codeSlice_at_eq sl.d56 5 (by decide) rfl) a4 pca4
    have hm0_a5 : a5.mem = s0.mem := ma5.trans hm0_a4
    have hBout : Bout = B1 := by dsimp [Bout]; rw [ite_eq_left hi]
    rw [hBout]
    exact ⟨a5, _, _, cells, ((((ca1.trans ca2).trans ca3).trans ca4).trans ca5), by omega, by omega,
      pca5, hreal0.of_mem_eq hm0_a5, hB1, BaseNonBasisWideEq.refl cells, fun _ => rfl,
      SlotsBelowEq.of_mem_eq hm0_a5, (ra5 .x29).trans h29_a4, (ra5 .x30).trans h30_a4⟩
  · have hne : a3.getReg .x21 ≠ a3.getReg .x22 := by
      rw [ha3_21, ha3_22]; intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega),
          Nat.mod_eq_of_lt (by omega)] at this; exact hi this
    rw [ite_eq_left hne] at pca4
    have hBout : Bout = Hex.Matrix.rowSwap B1 ⟨pos + i.val, by omega⟩ ⟨pos + (s - 1), by omega⟩ := by
      dsimp [Bout]; rw [ite_eq_right hi]
    rw [hBout]
    let Bsw := Hex.Matrix.rowSwap B1 ⟨pos + i.val, by omega⟩ ⟨pos + (s - 1), by omega⟩
    -- `6851..6852`: `SLOT_W3_J := s - 1`, `SLOT_R := 0`
    obtain ⟨a5, ca5, pca5, hreal5, hJ5, hsl5, ra5⟩ := ex_w3_store_slot (slot := SLOT_W3_J) (by omega) .x22
      (by unfold SLOT_W3_J; decide) (codeSlice_at_eq sl.d41 11 (by decide) rfl) a4 pca4 h29_a4 (hreal0.of_mem_eq hm0_a4) acc
    obtain ⟨a6, ca6, pca6, hreal6, hR6, hsl6, ra6⟩ := ex_w3_store_slot (slot := SLOT_R) (by omega) .x0
      (by unfold SLOT_R; decide) (codeSlice_at_eq sl.d41 12 (by decide) rfl) a5 pca5 ((ra5 .x29).trans h29_a4) hreal5 acc
    have hsl_0_a6 : ∀ slot < 64, slot ≠ SLOT_W3_J → slot ≠ SLOT_R →
        a6.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot) := fun slot hs64 h1 h2 =>
      (hsl6 slot hs64 h2).trans ((hsl5 slot hs64 h1).trans (getMem_of_mem_eq hm0_a4 _))
    -- Swap column loop `col = 0 .. k - 1`
    have hLoop : ∀ (fuel col : Nat) (hfc : col + fuel = k) (curC : AnyCell → Int) (st : State),
        st.pc = pcAt IDX_W3_DI_SWP_HEAD →
        st.getReg .x29 = BitVec.ofNat 64 heap →
        st.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k →
        st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos →
        st.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 i.val →
        st.getMem (slotAddress heap SLOT_W3_J) = BitVec.ofNat 64 (s - 1) →
        st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 col →
        W3Realizes cfg st heap live w3Live curC w3Cells words w3Words →
        (∀ r c : Fin k, curC (.base ⟨.basis, 1024 * r.val + c.val⟩) =
          if (r.val = pos + i.val ∨ r.val = pos + (s - 1)) ∧ c.val < col then (Bsw.row r)[c] else (B1.row r)[c]) →
        BaseNonBasisWideEq cells curC →
        (∀ c : BkzCell, curC (.bkz c) = cells (.bkz c)) →
        ∃ st' bs bc curC',
          Cps (bkzImage cfg) regions st st' bs bc ∧
          bs ≤ 520 * fuel + 6 ∧ bc ≤ 520 * fuel + 6 ∧
          st'.pc = pcAt IDX_W3_DI_DONE ∧
          W3Realizes cfg st' heap live w3Live curC' w3Cells words w3Words ∧
          HasBasisMat k Bsw curC' ∧
          BaseNonBasisWideEq cells curC' ∧
          (∀ c : BkzCell, curC' (.bkz c) = cells (.bkz c)) ∧
          SlotsBelowEq heap 54 st st' ∧
          st'.getReg .x29 = BitVec.ofNat 64 heap ∧
          st'.getReg .x30 = st.getReg .x30 := by
      intro fuel
      induction fuel with
      | zero =>
        intro col hfc curC st hpc h29' hK' hP' hI' hJ' hR' hreal hmat hnbw hbkz
        obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
          (codeSlice_at_eq sl.d41 13 (by decide) rfl) st hpc h29' acc.toBkz
        obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_K) (by omega) .x22 (by decide) (by unfold SLOT_K; decide)
          (codeSlice_at_eq sl.d41 14 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
        obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_SWP_EXIT; omega)
          .x21 .x22 (codeSlice_at_eq sl.d41 15 (by decide) rfl) (codeSlice_at_eq sl.d41 16 (by decide) rfl) t2 pc2
        have hge : ¬ ((t2.getReg .x21).toNat < (t2.getReg .x22).toNat) := by
          rw [r2 .x21 (by decide), r1_21, hR', r2_22, getMem_of_mem_eq m1 _, hK',
              BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [ite_eq_right hge] at pc3
        have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
        refine ⟨t3, _, _, curC, (c1.trans c2).trans c3, by omega, by omega, pc3, hreal.of_mem_eq hm03,
          ?_, hnbw, hbkz, SlotsBelowEq.of_mem_eq hm03,
          (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29')),
          (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))⟩
        intro r c; rw [hmat r c]
        by_cases hr : r.val = pos + i.val ∨ r.val = pos + (s - 1)
        · rw [ite_eq_left ⟨hr, by have := c.isLt; omega⟩]
        · rw [ite_eq_right (by intro h; exact hr h.1)]
          rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
          dsimp only [Bsw]; rw [Hex.Matrix.getElem_rowSwap]
          have h1 : r ≠ ⟨pos + i.val, by omega⟩ := fun h => hr (Or.inl (congrArg Fin.val h))
          have h2 : r ≠ ⟨pos + (s - 1), by omega⟩ := fun h => hr (Or.inr (congrArg Fin.val h))
          rw [ite_eq_right h1, ite_eq_right h2]
      | succ fuel ih =>
        intro col hfc curC st hpc h29' hK' hP' hI' hJ' hR' hreal hmat hnbw hbkz
        have hcol_lt : col < k := by omega
        let cFin : Fin k := ⟨col, hcol_lt⟩
        let bI : Cell := ⟨.basis, 1024 * (pos + i.val) + col⟩
        let bL : Cell := ⟨.basis, 1024 * (pos + (s - 1)) + col⟩
        have hbIP : bI.placed := basis_placed_of_lt (by omega) (by omega)
        have hbLP : bL.placed := basis_placed_of_lt (by omega) (by omega)
        have hIL_ne : bI ≠ bL := by intro h; injection h with _ hidx; have := nu_idx_inj (by omega) (by omega) hidx; omega
        have hval_bI : curC (.base bI) = (B1.row ⟨pos + i.val, by omega⟩)[cFin] := by
          simpa [bI, cFin] using hmat ⟨pos + i.val, by omega⟩ cFin
        have hval_bL : curC (.base bL) = (B1.row ⟨pos + (s - 1), by omega⟩)[cFin] := by
          simpa [bL, cFin] using hmat ⟨pos + (s - 1), by omega⟩ cFin
        -- `6853..6887`: `wide[0] := bI`
        obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
          (codeSlice_at_eq sl.d41 13 (by decide) rfl) st hpc h29' acc.toBkz
        obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_K) (by omega) .x22 (by decide) (by unfold SLOT_K; decide)
          (codeSlice_at_eq sl.d41 14 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
        obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DI_SWP_EXIT; omega)
          .x21 .x22 (codeSlice_at_eq sl.d41 15 (by decide) rfl) (codeSlice_at_eq sl.d41 16 (by decide) rfl) t2 pc2
        have hlt : (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
          rw [r2 .x21 (by decide), r1_21, hR', r2_22, getMem_of_mem_eq m1 _, hK',
              BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [ite_eq_left hlt] at pc3
        have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
        have h29_3 : t3.getReg .x29 = BitVec.ofNat 64 heap :=
          (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29'))
        have h30_3 : t3.getReg .x30 = st.getReg .x30 :=
          (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
        obtain ⟨t4, c4, pc4, m4, r4_21, r4⟩ := ex_load_slot (slot := SLOT_POS) (by omega) .x21 (by decide) (by unfold SLOT_POS; decide)
          (codeSlice_at_eq sl.d41 17 (by decide) rfl) t3 pc3 h29_3 acc.toBkz
        obtain ⟨t5, c5, pc5, m5, r5_22, r5⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x22 (by decide) (by unfold SLOT_W3_I; decide)
          (codeSlice_at_eq sl.d41 18 (by decide) rfl) t4 pc4 ((r4 .x29 (by decide)).trans h29_3) acc.toBkz
        obtain ⟨t6, c6, pc6, m6, r6_21, r6⟩ := ex_add (by omega) .x21 .x21 .x22 (by decide)
          (codeSlice_at_eq sl.d41 19 (by decide) rfl) t5 pc5
        have h6_21 : t6.getReg .x21 = BitVec.ofNat 64 (pos + i.val) := by
          rw [r6_21, r5 .x21 (by decide), r4_21, getMem_of_mem_eq hm03 _, hP',
              r5_22, getMem_of_mem_eq (m4.trans hm03) _, hI', ← BitVec.ofNat_add]
        obtain ⟨t7, c7, pc7, m7, r7_23, r7⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x23 (by decide) (by unfold SLOT_R; decide)
          (codeSlice_at_eq sl.d41 20 (by decide) rfl) t6 pc6
          ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h29_3))) acc.toBkz
        obtain ⟨t8, c8, pc8, m8, r8_24, r8⟩ := ex_matrixIdx (by omega) .x24 .x21 .x23 (by decide) (by decide)
          (by omega) sl.d42 t7 pc7 ((r7 .x21 (by decide)).trans h6_21)
          (r7_23.trans ((getMem_of_mem_eq (m6.trans (m5.trans (m4.trans hm03))) _).trans hR'))
        have hm08 : t8.mem = st.mem := m8.trans (m7.trans (m6.trans (m5.trans (m4.trans hm03))))
        have h29_8 : t8.getReg .x29 = BitVec.ofNat 64 heap :=
          (r8 .x29 (by decide)).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h29_3))))
        obtain ⟨t9, c9, pc9, hreal9, hT0_9, hsl9, r9⟩ := ex_w3_store_slot (slot := SLOT_TMP0) (by omega) .x24
          (by unfold SLOT_TMP0; decide) (codeSlice_at_eq sl.d43 0 (by decide) rfl) t8 pc8 h29_8 (hreal.of_mem_eq hm08) acc
        obtain ⟨t10, c10, pc10, m10, r10_18, r10⟩ := ex_loadCellPtrReg (by omega) .x18 .x24
          (by decide) (by decide) (by decide) (by decide) (by decide)
          Kind.basis.base Kind.basis.stride (by decide) (by decide) sl.d44 t9 pc9 ((r9 .x29).trans h29_8) ((r9 .x24).trans r8_24)
        obtain ⟨t11, c11, pc11, m11, r11_20, r11⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
          Kind.wide.base Kind.wide.stride 0 (by decide) sl.d45 t10 pc10 ((r10 .x29 (by decide) (by decide)).trans ((r9 .x29).trans h29_8))
        have hm9_11 : t11.mem = t9.mem := m11.trans m10
        have hreal11 := hreal9.of_mem_eq hm9_11
        have hlen_I : Digit32Cell.usedLength t11 (bI.pointer heap) ≤ 19 :=
          hreal11.usedLength_le_base bI hbIP (by decide) (by rw [hval_bI]; exact hRowI cFin)
        obtain ⟨t12, hres12, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.d46 0 (by decide) rfl)
          t11 pc11 hreal11 acc (.bkz (.base bI)) (.bkz (.base ⟨.wide, 0⟩)) hbIP trivial hw0P (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
          ((r11 .x18 (by decide)).trans r10_18) r11_20 _ rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
        have h29_12 : t12.getReg .x29 = BitVec.ofNat 64 heap :=
          (hres12.registers .x29 (Or.inl rfl)).trans ((r11 .x29 (by decide)).trans ((r10 .x29 (by decide) (by decide)).trans ((r9 .x29).trans h29_8)))
        have h30_12 : t12.getReg .x30 = st.getReg .x30 :=
          (hres12.registers .x30 (Or.inr rfl)).trans ((r11 .x30 (by decide)).trans ((r10 .x30 (by decide) (by decide)).trans ((r9 .x30).trans
            ((r8 .x30 (by decide)).trans ((r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h30_3))))))))
        have hsl_0_12 : ∀ slot < 64, slot ≠ SLOT_TMP0 → t12.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) :=
          fun slot hs64 hne => (hres12.controls slot hs64).trans ((getMem_of_mem_eq hm9_11 _).trans ((hsl9 slot hs64 hne).trans (getMem_of_mem_eq hm08 _)))
        have hT0_12 : t12.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 (1024 * (pos + i.val) + col) :=
          (hres12.controls SLOT_TMP0 (by unfold SLOT_TMP0; decide)).trans ((getMem_of_mem_eq hm9_11 _).trans (hT0_9.trans r8_24))
        -- `6888..6926`: `bI := bL`
        obtain ⟨t13, c13, pc13, m13, r13_21, r13⟩ := ex_load_slot (slot := SLOT_POS) (by omega) .x21 (by decide) (by unfold SLOT_POS; decide)
          (codeSlice_at_eq sl.d46 1 (by decide) rfl) t12 hres12.pc h29_12 acc.toBkz
        obtain ⟨t14, c14, pc14, m14, r14_22, r14⟩ := ex_load_slot (slot := SLOT_W3_J) (by omega) .x22 (by decide) (by unfold SLOT_W3_J; decide)
          (codeSlice_at_eq sl.d46 2 (by decide) rfl) t13 pc13 ((r13 .x29 (by decide)).trans h29_12) acc.toBkz
        obtain ⟨t15, c15, pc15, m15, r15_21, r15⟩ := ex_add (by omega) .x21 .x21 .x22 (by decide)
          (codeSlice_at_eq sl.d46 3 (by decide) rfl) t14 pc14
        have h15_21 : t15.getReg .x21 = BitVec.ofNat 64 (pos + (s - 1)) := by
          rw [r15_21, r14 .x21 (by decide), r13_21, hsl_0_12 SLOT_POS (by unfold SLOT_POS; decide) (by decide), hP',
              r14_22, getMem_of_mem_eq m13 _, hsl_0_12 SLOT_W3_J (by unfold SLOT_W3_J; decide) (by decide), hJ', ← BitVec.ofNat_add]
        obtain ⟨t16, c16, pc16, m16, r16_23, r16⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x23 (by decide) (by unfold SLOT_R; decide)
          (codeSlice_at_eq sl.d46 4 (by decide) rfl) t15 pc15
          ((r15 .x29 (by decide)).trans ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans h29_12))) acc.toBkz
        obtain ⟨t17, c17, pc17, m17, r17_24, r17⟩ := ex_matrixIdx (by omega) .x24 .x21 .x23 (by decide) (by decide)
          (by omega) sl.d47 t16 pc16 ((r16 .x21 (by decide)).trans h15_21)
          (r16_23.trans ((getMem_of_mem_eq (m15.trans (m14.trans m13)) _).trans ((hsl_0_12 SLOT_R (by unfold SLOT_R; decide) (by decide)).trans hR')))
        have hm12_17 : t17.mem = t12.mem := m17.trans (m16.trans (m15.trans (m14.trans m13)))
        have h29_17 : t17.getReg .x29 = BitVec.ofNat 64 heap :=
          (r17 .x29 (by decide)).trans ((r16 .x29 (by decide)).trans ((r15 .x29 (by decide)).trans ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans h29_12))))
        obtain ⟨t18, c18, pc18, hreal18, hT1_18, hsl18, r18⟩ := ex_w3_store_slot (slot := SLOT_TMP1) (by omega) .x24
          (by unfold SLOT_TMP1; decide) (codeSlice_at_eq sl.d48 0 (by decide) rfl) t17 pc17 h29_17 (hres12.realizes.of_mem_eq hm12_17) acc
        obtain ⟨t19, c19, pc19, m19, r19_18, r19⟩ := ex_loadCellPtrReg (by omega) .x18 .x24
          (by decide) (by decide) (by decide) (by decide) (by decide)
          Kind.basis.base Kind.basis.stride (by decide) (by decide) sl.d49 t18 pc18 ((r18 .x29).trans h29_17) ((r18 .x24).trans r17_24)
        obtain ⟨t20, c20, pc20, m20, r20_24, r20⟩ := ex_load_slot (slot := SLOT_TMP0) (by omega) .x24 (by decide) (by unfold SLOT_TMP0; decide)
          (codeSlice_at_eq sl.d50 0 (by decide) rfl) t19 pc19 ((r19 .x29 (by decide) (by decide)).trans ((r18 .x29).trans h29_17)) acc.toBkz
        have h20_24 : t20.getReg .x24 = BitVec.ofNat 64 (1024 * (pos + i.val) + col) :=
          r20_24.trans ((getMem_of_mem_eq m19 _).trans ((hsl18 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans ((getMem_of_mem_eq hm12_17 _).trans hT0_12)))
        obtain ⟨t21, c21, pc21, m21, r21_20, r21⟩ := ex_loadCellPtrReg (by omega) .x20 .x24
          (by decide) (by decide) (by decide) (by decide) (by decide)
          Kind.basis.base Kind.basis.stride (by decide) (by decide) sl.d51 t20 pc20
          ((r20 .x29 (by decide)).trans ((r19 .x29 (by decide) (by decide)).trans ((r18 .x29).trans h29_17))) h20_24
        have hm18_21 : t21.mem = t18.mem := m21.trans (m20.trans m19)
        have hreal21 := hreal18.of_mem_eq hm18_21
        have hlen_L : Digit32Cell.usedLength t21 (bL.pointer heap) ≤ 19 := by
          apply hreal21.usedLength_le_base bL hbLP (by decide)
          have hne : AnyCell.base bL ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
          simp only [updateBkzCells, updateMap, hne, ↓reduceIte, hval_bL]; exact hRowLast cFin
        obtain ⟨t22, hres22, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.d52 0 (by decide) rfl)
          t21 pc21 hreal21 acc (.bkz (.base bL)) (.bkz (.base bI)) hbLP trivial hbIP
          (fun h => hIL_ne (AnyCell.base.inj (W3AnyCell.bkz.inj h)))
          ((r21 .x18 (by decide) (by decide)).trans ((r20 .x18 (by decide)).trans r19_18)) r21_20 _ rfl
          (by change Digit32Cell.usedLength t21 (bL.pointer heap) ≤ Kind.basis.capacity; rw [show Kind.basis.capacity = 19 from rfl]; omega)
        have h29_22 : t22.getReg .x29 = BitVec.ofNat 64 heap :=
          (hres22.registers .x29 (Or.inl rfl)).trans
            ((r21 .x29 (by decide) (by decide)).trans ((r20 .x29 (by decide)).trans ((r19 .x29 (by decide) (by decide)).trans ((r18 .x29).trans h29_17))))
        have h30_22 : t22.getReg .x30 = st.getReg .x30 :=
          (hres22.registers .x30 (Or.inr rfl)).trans
            ((r21 .x30 (by decide) (by decide)).trans ((r20 .x30 (by decide)).trans ((r19 .x30 (by decide) (by decide)).trans ((r18 .x30).trans
              ((r17 .x30 (by decide)).trans ((r16 .x30 (by decide)).trans ((r15 .x30 (by decide)).trans ((r14 .x30 (by decide)).trans ((r13 .x30 (by decide)).trans h30_12)))))))))
        -- `6927..6955`: `bL := wide[0]`, `SLOT_R := col + 1`, `JAL SWP_HEAD`
        obtain ⟨t23, c23, pc23, m23, r23_18, r23⟩ := ex_loadCellPtrConst (by omega) .x18 (by decide) (by decide)
          Kind.wide.base Kind.wide.stride 0 (by decide) sl.d53 t22 hres22.pc h29_22
        obtain ⟨t24, c24, pc24, m24, r24_24, r24⟩ := ex_load_slot (slot := SLOT_TMP1) (by omega) .x24 (by decide) (by unfold SLOT_TMP1; decide)
          (codeSlice_at_eq sl.d54 0 (by decide) rfl) t23 pc23 ((r23 .x29 (by decide)).trans h29_22) acc.toBkz
        have h24_24 : t24.getReg .x24 = BitVec.ofNat 64 (1024 * (pos + (s - 1)) + col) :=
          r24_24.trans ((getMem_of_mem_eq m23 _).trans ((hres22.controls SLOT_TMP1 (by unfold SLOT_TMP1; decide)).trans
            ((getMem_of_mem_eq hm18_21 _).trans (hT1_18.trans r17_24))))
        obtain ⟨t25, c25, pc25, m25, r25_20, r25⟩ := ex_loadCellPtrReg (by omega) .x20 .x24
          (by decide) (by decide) (by decide) (by decide) (by decide)
          Kind.basis.base Kind.basis.stride (by decide) (by decide) sl.d55 t24 pc24
          ((r24 .x29 (by decide)).trans ((r23 .x29 (by decide)).trans h29_22)) h24_24
        have hm22_25 : t25.mem = t22.mem := m25.trans (m24.trans m23)
        have hreal25 := hres22.realizes.of_mem_eq hm22_25
        have hlen_w0 : Digit32Cell.usedLength t25 ((Cell.mk .wide 0).pointer heap) ≤ 19 := by
          apply hreal25.usedLength_le_base ⟨.wide, 0⟩ hw0P (by decide)
          have hne : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base bI := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
          simp only [updateBkzCells, updateMap, hne, ↓reduceIte, w3CellVal, hval_bI]; exact hRowI cFin
        obtain ⟨t26, hres26, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.d56 0 (by decide) rfl)
          t25 pc25 hreal25 acc (.bkz (.base ⟨.wide, 0⟩)) (.bkz (.base bL)) hw0P trivial hbLP (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
          ((r25 .x18 (by decide) (by decide)).trans ((r24 .x18 (by decide)).trans r23_18)) r25_20 _ rfl
          (by change Digit32Cell.usedLength t25 ((Cell.mk .wide 0).pointer heap) ≤ Kind.basis.capacity; rw [show Kind.basis.capacity = 19 from rfl]; omega)
        have h29_26 : t26.getReg .x29 = BitVec.ofNat 64 heap :=
          (hres26.registers .x29 (Or.inl rfl)).trans ((r25 .x29 (by decide) (by decide)).trans ((r24 .x29 (by decide)).trans ((r23 .x29 (by decide)).trans h29_22)))
        have h30_26 : t26.getReg .x30 = st.getReg .x30 :=
          (hres26.registers .x30 (Or.inr rfl)).trans ((r25 .x30 (by decide) (by decide)).trans ((r24 .x30 (by decide)).trans ((r23 .x30 (by decide)).trans h30_22)))
        have hsl_0_26 : ∀ slot < 64, slot ≠ SLOT_TMP0 → slot ≠ SLOT_TMP1 →
            t26.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hs64 h1 h2 =>
          (hres26.controls slot hs64).trans ((getMem_of_mem_eq hm22_25 _).trans ((hres22.controls slot hs64).trans
            ((getMem_of_mem_eq hm18_21 _).trans ((hsl18 slot hs64 h2).trans ((getMem_of_mem_eq hm12_17 _).trans (hsl_0_12 slot hs64 h1))))))
        obtain ⟨t27, c27, pc27, m27, r27_21, r27⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
          (codeSlice_at_eq sl.d56 1 (by decide) rfl) t26 hres26.pc h29_26 acc.toBkz
        obtain ⟨t28, c28, pc28, m28, r28_21, r28⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
          (codeSlice_at_eq sl.d56 2 (by decide) rfl) t27 pc27
        have h28_21 : t28.getReg .x21 = BitVec.ofNat 64 (col + 1) := by
          rw [r28_21, r27_21, hsl_0_26 SLOT_R (by unfold SLOT_R; decide) (by decide) (by decide), hR',
              show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        obtain ⟨t29, c29, pc29, hreal29, hR29, hsl29, r29⟩ := ex_w3_store_slot (slot := SLOT_R) (by omega) .x21
          (by unfold SLOT_R; decide) (codeSlice_at_eq sl.d56 3 (by decide) rfl) t28 pc28
          ((r28 .x29 (by decide)).trans ((r27 .x29 (by decide)).trans h29_26)) (hres26.realizes.of_mem_eq (m28.trans m27)) acc
        obtain ⟨t30, c30, pc30, m30, r30⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DI_SWP_HEAD; omega)
          (codeSlice_at_eq sl.d56 4 (by decide) rfl) t29 pc29
        have hsl_0_30 : ∀ slot < 64, slot ≠ SLOT_R → slot ≠ SLOT_TMP0 → slot ≠ SLOT_TMP1 →
            t30.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hs64 h1 h2 h3 =>
          (getMem_of_mem_eq m30 _).trans ((hsl29 slot hs64 h1).trans ((getMem_of_mem_eq (m28.trans m27) _).trans (hsl_0_26 slot hs64 h2 h3)))
        let cm0 := updateBkzCells curC (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal curC w3Cells (.bkz (.base bI)))
        let cm1 := updateBkzCells cm0 (.bkz (.base bI)) (w3CellVal cm0 w3Cells (.bkz (.base bL)))
        let curC1 := updateBkzCells cm1 (.bkz (.base bL)) (w3CellVal cm1 w3Cells (.bkz (.base ⟨.wide, 0⟩)))
        have hmat1 : ∀ r c : Fin k, curC1 (.base ⟨.basis, 1024 * r.val + c.val⟩) =
            if (r.val = pos + i.val ∨ r.val = pos + (s - 1)) ∧ c.val < col + 1 then (Bsw.row r)[c] else (B1.row r)[c] := by
          intro r c
          by_cases hrcI : r.val = pos + i.val ∧ c.val = col
          · have heq : (AnyCell.base ⟨.basis, 1024 * r.val + c.val⟩) = .base bI := by congr 1; dsimp [bI]; rw [hrcI.1, hrcI.2]
            have h1 : AnyCell.base bI ≠ AnyCell.base bL := fun h => hIL_ne (AnyCell.base.inj h)
            have h2 : AnyCell.base bL ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
            rw [heq]; simp only [curC1, cm1, cm0, updateBkzCells, updateMap, h1, h2, ↓reduceIte, w3CellVal, hval_bL]
            rw [ite_eq_left ⟨Or.inl hrcI.1, by omega⟩, Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
            dsimp only [Bsw]
            have hne_l : r ≠ ⟨pos + (s - 1), by omega⟩ := by
              intro h; have h1' : r.val = pos + (s - 1) := congrArg Fin.val h
              have h2' : r.val = pos + i.val := hrcI.1; exact hi (by omega)
            rw [Hex.Matrix.getElem_rowSwap, ite_eq_left (Fin.ext hrcI.1 : r = ⟨pos + i.val, by omega⟩), ite_eq_right hne_l]
            exact congrArg (fun x : Fin k => B1[(⟨pos + (s - 1), by omega⟩ : Fin k)][x]) (Fin.ext hrcI.2.symm : cFin = c)
          · by_cases hrcL : r.val = pos + (s - 1) ∧ c.val = col
            · have heq : (AnyCell.base ⟨.basis, 1024 * r.val + c.val⟩) = .base bL := by congr 1; dsimp [bL]; rw [hrcL.1, hrcL.2]
              have h1 : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base bI := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
              rw [heq]; simp only [curC1, cm1, cm0, updateBkzCells, updateMap, h1, ↓reduceIte, w3CellVal, hval_bI]
              rw [ite_eq_left ⟨Or.inr hrcL.1, by omega⟩, Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
              dsimp only [Bsw]
              have hne_i : r ≠ ⟨pos + i.val, by omega⟩ := by
                intro h
                have h1' : r.val = pos + i.val := congrArg Fin.val h
                have h2' : r.val = pos + (s - 1) := hrcL.1
                exact hi (by omega)
              have heq_l : r = ⟨pos + (s - 1), by omega⟩ := Fin.ext hrcL.1
              rw [Hex.Matrix.getElem_rowSwap, ite_eq_right hne_i, ite_eq_left heq_l]
              exact congrArg (fun x : Fin k => B1[(⟨pos + i.val, by omega⟩ : Fin k)][x]) (Fin.ext hrcL.2.symm : cFin = c)
            · have hneI : (AnyCell.base ⟨.basis, 1024 * r.val + c.val⟩) ≠ .base bI := fun h => by
                injection h with h'; injection h' with _ hidx; exact hrcI (nu_idx_inj (by omega) (by omega) hidx)
              have hneL : (AnyCell.base ⟨.basis, 1024 * r.val + c.val⟩) ≠ .base bL := fun h => by
                injection h with h'; injection h' with _ hidx; exact hrcL (nu_idx_inj (by omega) (by omega) hidx)
              have hne0 : (AnyCell.base ⟨.basis, 1024 * r.val + c.val⟩) ≠ .base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
              simp only [curC1, cm1, cm0, updateBkzCells, updateMap, hneI, hneL, hne0, ↓reduceIte]
              rw [hmat r c]
              by_cases h1 : (r.val = pos + i.val ∨ r.val = pos + (s - 1)) ∧ c.val < col
              · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
              · rw [ite_eq_right h1, ite_eq_right (by intro h2; rcases h2.1 with ha | hb <;> [exact hrcI ⟨ha, by omega⟩; exact hrcL ⟨hb, by omega⟩])]
        have hnbw1 : BaseNonBasisWideEq cells curC1 := hnbw.trans fun c hnb hnw => by
          have h1 : AnyCell.base c ≠ AnyCell.base bL := fun h => hnb (congrArg Cell.kind (AnyCell.base.inj h))
          have h2 : AnyCell.base c ≠ AnyCell.base bI := fun h => hnb (congrArg Cell.kind (AnyCell.base.inj h))
          have h3 : AnyCell.base c ≠ AnyCell.base ⟨.wide, 0⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
          simp only [curC1, cm1, cm0, updateBkzCells, updateMap, h1, h2, h3, ↓reduceIte]
        have hbkz1 : ∀ c : BkzCell, curC1 (.bkz c) = cells (.bkz c) := fun c => by
          have h1 : AnyCell.bkz c ≠ AnyCell.base bL := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
          have h2 : AnyCell.bkz c ≠ AnyCell.base bI := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
          have h3 : AnyCell.bkz c ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
          simp only [curC1, cm1, cm0, updateBkzCells, updateMap, h1, h2, h3, ↓reduceIte]; exact hbkz c
        obtain ⟨t31, bs31, bc31, curC2, c31, hbs31, hbc31, pc31, hreal31, hmat31, hnbw31, hbkz31, hsl31, h29_31, h30_31⟩ :=
          ih (col + 1) (by omega) curC1 t30 pc30
            ((r30 .x29).trans ((r29 .x29).trans ((r28 .x29 (by decide)).trans ((r27 .x29 (by decide)).trans h29_26))))
            ((hsl_0_30 SLOT_K (by unfold SLOT_K; decide) (by decide) (by decide) (by decide)).trans hK')
            ((hsl_0_30 SLOT_POS (by unfold SLOT_POS; decide) (by decide) (by decide) (by decide)).trans hP')
            ((hsl_0_30 SLOT_W3_I (by unfold SLOT_W3_I; decide) (by decide) (by decide) (by decide)).trans hI')
            ((hsl_0_30 SLOT_W3_J (by unfold SLOT_W3_J; decide) (by decide) (by decide) (by decide)).trans hJ')
            ((getMem_of_mem_eq m30 _).trans (hR29.trans h28_21)) (hreal29.of_mem_eq m30) hmat1 hnbw1 hbkz1
        have hcps_step := ((((((((((((((((((((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans hres12.execution).trans c13).trans c14).trans c15).trans c16).trans c17).trans c18).trans c19).trans c20).trans c21).trans hres22.execution).trans c23).trans c24).trans c25).trans hres26.execution).trans c27).trans c28).trans c29).trans c30
        dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hcps_step
        have hsl_step : SlotsBelowEq heap 54 st t30 := fun slot hsl => hsl_0_30 slot (by omega) (by unfold SLOT_R; omega) (by unfold SLOT_TMP0; omega) (by unfold SLOT_TMP1; omega)
        exact ⟨t31, _, _, curC2, hcps_step.trans c31, by omega, by omega, pc31, hreal31, hmat31, hnbw31, hbkz31,
          hsl_step.trans hsl31, h29_31,
          h30_31.trans ((r30 .x30).trans ((r29 .x30).trans ((r28 .x30 (by decide)).trans ((r27 .x30 (by decide)).trans h30_26))))⟩
    obtain ⟨stL, bsL, bcL, cellsL, hcL, hbsL, hbcL, hpcL, hrealL, hmatL, hnbwL, hbkzL, hslL, h29_L, h30_L⟩ :=
      hLoop k 0 (by omega) cells a6 pca6 ((ra6 .x29).trans ((ra5 .x29).trans h29_a4))
        ((hsl_0_a6 SLOT_K (by unfold SLOT_K; decide) (by decide) (by decide)).trans hK)
        ((hsl_0_a6 SLOT_POS (by unfold SLOT_POS; decide) (by decide) (by decide)).trans hPos)
        ((hsl_0_a6 SLOT_W3_I (by unfold SLOT_W3_I; decide) (by decide) (by decide)).trans hI)
        ((hsl6 SLOT_W3_J (by unfold SLOT_W3_J; decide) (by decide)).trans (hJ5.trans ((ra4 .x22).trans ha3_22)))
        (hR6.trans (MachineState.getReg_x0 a5)) hreal6
        (fun r c => by rw [ite_eq_right (by omega)]; exact hB1 r c)
        (BaseNonBasisWideEq.refl cells) (fun _ => rfl)
    obtain ⟨stFin, hcFin, hpcFin, hmFin, hrFin⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_AFTER_INSERT; omega)
      (codeSlice_at_eq sl.d56 5 (by decide) rfl) stL hpcL
    have hsl_0_a6_54 : SlotsBelowEq heap 54 s0 a6 := fun slot hsl =>
      hsl_0_a6 slot (by omega) (by unfold SLOT_W3_J; omega) (by unfold SLOT_R; omega)
    exact ⟨stFin, _, _, cellsL, ((((((ca1.trans ca2).trans ca3).trans ca4).trans ca5).trans ca6).trans hcL).trans hcFin,
      by omega, by omega, hpcFin, hrealL.of_mem_eq hmFin, hmatL, hnbwL, hbkzL,
      (hsl_0_a6_54.trans hslL).trans (SlotsBelowEq.of_mem_eq hmFin),
      (hrFin .x29).trans h29_L, (hrFin .x30).trans (h30_L.trans ((ra6 .x30).trans ((ra5 .x30).trans h30_a4)))⟩

def blk38CyclesBound (k s B : Nat) : Nat :=
  s * B * (1700 * k + 55 * s + 120) + s * (45 * k + 125) + 520 * k + 100

/-- **Master `blk38_dualInsert` Execution Theorem (`6524..6956`)**:
Given any nonzero dual coordinate vector `z : Fin (stop - pos) → ℤ` with `∀ u, (z u).natAbs < 2 ^ B`
(`B ≤ 62`) and basis matrix `Bmat` whose entries satisfy `|(Bmat.row r)[c]| < R` with
`2 * (2 ^ B) * R ≤ 2 ^ (32 * 19)`, executes `blk38_dualInsert` to `IDX_W3_AFTER_INSERT`, updating
the basis cells BIT-FOR-BIT to `DualInsertMath.dualInsert Bmat pos stop z`! -/
theorem blk38_dualInsert_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop B R : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k) (hk : k ≤ 1024)
    (hsB : stop - pos ≤ cfg.beta) (hsD : stop - pos ≤ dualNuDim cfg)
    (hB62 : B ≤ 62) (hRpos : 0 < R) (hcap : max 1 (2 * 2 ^ B) * R ≤ 2 ^ (32 * 19))
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (Bmat : Hex.Matrix Int k k) (hBmat : HasBasisMat k Bmat cells)
    (hEntry : ∀ r c : Fin k, ((Bmat.row r)[c]).natAbs < R)
    (z : Fin (stop - pos) → Int) (hz : z ≠ 0)
    (hBestZ : ∀ u : Fin (stop - pos), words ⟨.bkzBestZ, u.val⟩ = BitVec.ofInt 64 (z u))
    (hZBound : ∀ u : Fin (stop - pos), (z u).natAbs < 2 ^ B)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_DUAL_INSERT)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hK : s0.getMem (slotAddress heap SLOT_K) = BitVec.ofNat 64 k)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs bc live' cells' words' w3Words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ blk38CyclesBound k (stop - pos) B ∧
      bc ≤ blk38CyclesBound k (stop - pos) B ∧
      t.pc = pcAt IDX_W3_AFTER_INSERT ∧
      W3Realizes cfg t heap live' w3Live cells' w3Cells words' w3Words' ∧
      (∀ c, live c → live' c) ∧
      HasBasisMat k (dualInsert Bmat pos stop z) cells' ∧
      BaseNonBasisWideEq cells cells' ∧
      (∀ c : BkzCell, c ≠ ⟨.bkzSmall, 0⟩ → cells' (.bkz c) = cells (.bkz c)) ∧
      (∀ w : BkzWord, w ≠ ⟨.bkzScalarTmp, 0⟩ → words' w = words w) ∧
      (∀ w : W3Word, w.kind ≠ .w3DualY → w3Words' w = w3Words w) ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 := by
  let s := stop - pos
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hstop' : pos + s ≤ k := by dsimp [s]; omega
  have hZ63 : ∀ u : Fin s, |z u| < (2 : Int) ^ 63 := fun u => by
    have h1 := hZBound u
    have h2 : (2 : Nat) ^ B ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) hB62
    have h3 : (z u).natAbs < 2 ^ 63 := by omega
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h3
  -- Phase 1 (`6524..6614`): `blk38_neg_loop_at`
  obtain ⟨s1, bs1, bc1, cells1, w3Words1, hc1, hbs1, hbc1, hpc1, hreal1, hB0_mat, hnbw1, hbkz1, hY1, hWO1, hsl1, h29_1, h30_1⟩ :=
    blk38_neg_loop_at hcfg hw3 hpos hstop hk hsB hsD acc Bmat hBmat z hBestZ hZ63 s0 hpc0 h29 hK hPos hS hreal0
  let y : Fin s → Int := revCoord z
  let B0 : Hex.Matrix Int k k := negateNegRowsAux pos hstop' y s le_rfl Bmat
  let curY0 : Fin s → Nat := zAbs y
  -- `B0` has identical entry magnitudes `< R` (only row signs flipped!)
  have hB0_entry : ∀ r c : Fin k, ((B0.row r)[c]).natAbs < R := by
    have haux : ∀ (m : Nat) (hm : m ≤ s) (r c : Fin k),
        (((negateNegRowsAux pos hstop' y m hm Bmat).row r)[c]).natAbs = ((Bmat.row r)[c]).natAbs := by
      intro m
      induction m with
      | zero => intro _ r c; simp [negateNegRowsAux]
      | succ m ih =>
        intro hm r c
        simp only [negateNegRowsAux]
        split_ifs with hneg
        · rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_rowScale]
          split_ifs with hr
          · rw [← Hex.Matrix.getElem_row, Int.natAbs_mul, show (-1 : Int).natAbs = 1 from rfl, one_mul, ← hr]
            exact ih (by omega) r c
          · rw [← Hex.Matrix.getElem_row]; exact ih (by omega) r c
        · exact ih (by omega) r c
    intro r c; rw [haux s le_rfl r c]; exact hEntry r c
  have hnz0 : ∃ u : Fin s, 0 < curY0 u := by
    have hex : ∃ t : Fin s, z t ≠ 0 := by by_contra hall; push_neg at hall; exact hz (funext hall)
    obtain ⟨t, ht⟩ := hex
    refine ⟨⟨s - 1 - t.val, by omega⟩, ?_⟩
    have hidx : (⟨s - 1 - (s - 1 - t.val), by omega⟩ : Fin s) = t := Fin.ext (by dsimp; omega)
    have hne : y ⟨s - 1 - t.val, by omega⟩ ≠ 0 := by dsimp [y, revCoord]; rw [hidx]; exact ht
    exact Int.natAbs_pos.mpr hne
  have hY0_lt : ∀ u : Fin s, curY0 u < 2 ^ B := fun u => hZBound ⟨s - 1 - u.val, by omega⟩
  have hpot_le : bitPot curY0 ≤ s * B := bitPot_le_mul_bits curY0 hY0_lt
  have hinv0 : DualEntryInv pos hstop' B0 (2 ^ B) (2 * 2 ^ B) B0 curY0 :=
    DualEntryInv.init pos hstop' B0 curY0 (2 ^ B) (fun u => Nat.le_of_lt (hY0_lt u)) hnz0
  have h2B_63 : 2 ^ B < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega)
  -- Phase 2 (`6614..6846`): `blk38_while_loop_at` with `fuel := bitPot curY0`
  obtain ⟨s2, bs2, bc2, live2, cells2, words2, w3Words2, hc2, hbs2, hbc2, hpc2, hreal2, hlm2,
      hB2, hinv2, hnbw2, hbkz2, hw2, hWO2, hI2, hsl2, h29_2, h30_2⟩ :=
    blk38_while_loop_at hs hstop' hk hsD h2B_63 hRpos hcap hcfg hw3 acc B0 hB0_entry
      (bitPot curY0) B0 curY0 live w3Live cells1 w3Cells words w3Words1 s1
      hinv0 le_rfl hpc1 h29_1
      ((hsl1 SLOT_K (by unfold SLOT_K; decide)).trans hK)
      ((hsl1 SLOT_POS (by unfold SLOT_POS; decide)).trans hPos)
      ((hsl1 SLOT_S (by unfold SLOT_S; decide)).trans hS)
      hreal1 hB0_mat hY1
  let res := dualInsertLoop pos hs hstop' (bitPot curY0) B0 curY0
  let iTop : Fin s := (findTop2 hs res.2).1
  let lastIdx : Fin s := ⟨s - 1, by omega⟩
  -- Phase 3 (`6846..6956`): `blk38_swap_last_at`
  obtain ⟨s3, bs3, bc3, cells3, hc3, hbs3, hbc3, hpc3, hreal3, hB3, hnbw3, hbkz3, hsl3, h29_3, h30_3⟩ :=
    blk38_swap_last_at hs hstop' hk iTop hw3 acc res.1 hB2
      (hinv2.entry_natAbs_lt hB0_entry hcap hRpos iTop)
      (hinv2.entry_natAbs_lt hB0_entry hcap hRpos lastIdx)
      s2 hpc2 h29_2
      ((hsl2 SLOT_K (by unfold SLOT_K; decide)).trans ((hsl1 SLOT_K (by unfold SLOT_K; decide)).trans hK))
      ((hsl2 SLOT_POS (by unfold SLOT_POS; decide)).trans ((hsl1 SLOT_POS (by unfold SLOT_POS; decide)).trans hPos))
      ((hsl2 SLOT_S (by unfold SLOT_S; decide)).trans ((hsl1 SLOT_S (by unfold SLOT_S; decide)).trans hS))
      hI2 hreal2
  have hdual_eq : dualInsert Bmat pos stop z =
      (if iTop.val = s - 1 then res.1 else Hex.Matrix.rowSwap res.1 ⟨pos + iTop.val, by omega⟩ ⟨pos + (s - 1), by omega⟩) := by
    unfold dualInsert
    rw [dite_eq_left ⟨hs, hstop⟩]
  rw [← hdual_eq] at hB3
  have hpot_mul : bitPot curY0 * (1700 * k + 55 * s + 120) ≤ s * B * (1700 * k + 55 * s + 120) :=
    Nat.mul_le_mul_right _ hpot_le
  have hs_lin : s * (45 * k + 65) + 55 * s ≤ s * (45 * k + 125) := by
    have h1 : s * (45 * k + 65) + 55 * s = s * (45 * k + 120) := by ring
    have h2 : s * (45 * k + 120) ≤ s * (45 * k + 125) := Nat.mul_le_mul_left s (by omega)
    omega
  refine ⟨s3, _, _, live2, cells3, words2, w3Words2, (hc1.trans hc2).trans hc3,
    by unfold blk38CyclesBound; dsimp only [s] at hpot_mul hs_lin hbs1 hbs2 hbs3 ⊢; omega,
    by unfold blk38CyclesBound; dsimp only [s] at hpot_mul hs_lin hbc1 hbc2 hbc3 ⊢; omega,
    hpc3, hreal3, hlm2, hB3, (hnbw1.trans hnbw2).trans hnbw3,
    fun c hne => (hbkz3 c).trans ((hbkz2 c hne).trans (hbkz1 c)),
    hw2, fun w hne => (hWO2 w hne).trans (hWO1 w hne),
    (hsl1.trans hsl2).trans hsl3, h29_3, h30_3.trans (h30_2.trans h30_1)⟩

end HermiteSVP.Bkz.W3DualInsert

#print axioms HermiteSVP.Bkz.W3DualInsert.DualEntryInv.step
#print axioms HermiteSVP.Bkz.W3DualInsert.findTop2_eq_fold_from_two
#print axioms HermiteSVP.Bkz.W3DualInsert.blk38_dualInsert_at
