import Submission.MonotoneAepsSoundness
import Submission.Data

set_option autoImplicit false
set_option maxRecDepth 131072

namespace HermiteSVP.AepsDim128Schedules
open HermiteSVP.MonotoneAeps HermiteSVP.Gen

def packLane (op : SvpOp) : Nat :=
  (if op.isDual then 16384 else 0) + op.a * 128 + (op.c - 1)

def packChunk : List SvpOp → Nat
  | [] => 0
  | op :: rest => packLane op + 65536 * packChunk rest

def splitChunks4 : List SvpOp → List (List SvpOp)
  | [] => []
  | [a] => [[a]]
  | [a, b] => [[a, b]]
  | [a, b, c] => [[a, b, c]]
  | a :: b :: c :: d :: rest => [a, b, c, d] :: splitChunks4 rest

theorem splitChunks4_flatten : ∀ l : List SvpOp, (splitChunks4 l).flatten = l
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: rest => by simp [splitChunks4, splitChunks4_flatten rest]

theorem splitChunks4_nonempty : ∀ (l : List SvpOp) (ch : List SvpOp),
    ch ∈ splitChunks4 l → ch ≠ [] ∧ ch.length ≤ 4
  | [], _, h => by simp [splitChunks4] at h
  | [_], ch, h => by simp [splitChunks4] at h; subst h; simp
  | [_, _], ch, h => by simp [splitChunks4] at h; subst h; simp
  | [_, _, _], ch, h => by simp [splitChunks4] at h; subst h; simp
  | a :: b :: c :: d :: rest, ch, h => by
      simp only [splitChunks4, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact splitChunks4_nonempty rest ch h

def checkChunksEq : List Nat → List (List SvpOp) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | w :: ws, ch :: chs => (w == packChunk ch) && checkChunksEq ws chs

theorem checkChunksEq_getD : ∀ (l : List Nat) (chs : List (List SvpOp)),
    checkChunksEq l chs = true →
    ∀ i < chs.length, l.getD i 0 = packChunk (chs.getD i [])
  | _, [], _, _, hi => by simp at hi
  | [], _ :: _, h, _, _ => by simp [checkChunksEq] at h
  | w :: ws, ch :: chs, h, i, hi => by
      simp only [checkChunksEq, Bool.and_eq_true, beq_iff_eq] at h
      cases i with
      | zero => simpa [List.getD_eq_getElem?_getD] using h.1
      | succ j =>
        simpa [List.getD_eq_getElem?_getD] using
          checkChunksEq_getD ws chs h.2 j (by simp at hi; omega)

theorem checkChunksEq_arr_drop_getD {a : Array Nat} {st : Nat} {chs : List (List SvpOp)}
    (h : checkChunksEq (a.toList.drop st) chs = true) :
    ∀ i < chs.length, a.getD (st + i) 0 = packChunk (chs.getD i []) := fun i hi => by
  have h1 := checkChunksEq_getD (a.toList.drop st) chs h i hi
  have h2 : a.getD (st + i) 0 = (a.toList.drop st).getD i 0 := by
    rw [Array.getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    by_cases hlt : st + i < a.size
    · have hltL : st + i < a.toList.length := by simpa using hlt
      rw [dite_eq_left hlt, List.getElem?_eq_getElem hltL, Option.getD_some, Array.getElem_toList]; rfl
    · have hge : a.toList.length ≤ st + i := by simpa using Nat.le_of_not_lt hlt
      rw [dite_eq_right hlt, List.getElem?_eq_none hge, Option.getD_none]
  exact h2.trans h1

def checkTreeAt (k st nops : Nat) (t : AepsTree) : Bool :=
  let ops := stripLLL (compile false 0 k t)
  let chs := splitChunks4 ops
  t.wfBool &&
  decide (t.dim = k) &&
  decide (t.rank = 1) &&
  decide (logCert t ≤ 63865100) &&
  decide (ops.length = nops) &&
  decide (st + chs.length ≤ 6960) &&
  decide (dataTableWords.getD (k - 69) 0 = st * 65536 + nops) &&
  ops.all (fun op => decide (2 ≤ op.c - op.a ∧ op.c - op.a ≤ 28 ∧ op.c ≤ k ∧ op.a < 128 ∧ op.c ≤ 128)) &&
  checkChunksEq (dataTableWords.toList.drop st) chs

end HermiteSVP.AepsDim128Schedules
