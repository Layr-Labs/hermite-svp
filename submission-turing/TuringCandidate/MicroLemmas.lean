import TuringCandidate.Rep

/-!
# Shared lemma library for verifying the interpreter microcode

1. Tape-update vocabulary: `Tapes.set`, `Tapes.moveBy`, `Tapes.write`, and the
   characterisation of `Tapes.apply` for every helper action.
2. Exact `MExec` facts for the helper micro-instructions, `seqN`, tests.
3. Scanning loops (`scanTo`, `skipBl`) with exact step counts.
4. Encoding facts (`canon`, `regionBits`, `encodeEntry`, `logCells`, `encodeInstr`,
   `encodeText`, `textCells`).
5. `RepAt` plumbing: the per-tape decomposition `Rep0`/`Rep1`/`Rep2`.

## Idioms

* Straight-line code on one tape `k`: keep every state in *set-normal form*
  `τ.set k h f` (head `h`, contents `f`). Enter it with a primed lemma
  (`exec_mv' hh hf m`, `exec_wr'`, `exec_wrmv'`, `exec_scanTo_right' hh hf hnb hb`, …),
  stay in it with the `_at` lemmas (`exec_mvL_at`, `exec_wr_at`, `exec_scanTo_left_at`,
  `exec_ite_is_pos_at`, …), chain with `MExec.seq`, and fix up the final tapes and the
  step count once with `MExec.congr _ (by congr 1; ring) (by omega)`. The other two
  tapes come for free: `(τ.set k h f).heads j`/`.tapes j` simplify by `simp`.
* Loops: induction on the number of remaining iterations, generalising the tapes
  (see `exec_scanTo`), using `exec_while_isnt_step`/`exec_while_isnt_done` (and the `is`
  versions); or the packaged rules `exec_while_inv`, `exec_while_inv_le`.
* Tape contents are functions `ℤ → Symbol`; positions are integers, side goals go to
  `omega` (it understands `((n - m : ℕ) : ℤ)`), `Function.update_of_ne (by omega)`.
* `RepAt` is rebuilt per tape: `RepAt.of_parts`, with `Rep0.congr`/`Rep1.congr`/`Rep2.congr`
  for the untouched tapes.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-! ## 1. Tape-update vocabulary -/

theorem Tapes.ext {τ τ' : Tapes} (h : τ.heads = τ'.heads) (t : τ.tapes = τ'.tapes) : τ = τ' := by
  cases τ; cases τ'; simp_all

/-- Replace head `k` by `h` and the contents of tape `k` by `f`. -/
def Tapes.set (τ : Tapes) (k : Fin 3) (h : ℤ) (f : ℤ → Symbol) : Tapes :=
  ⟨Function.update τ.heads k h, Function.update τ.tapes k f⟩

/-- Head `k` shifted by `d`, contents unchanged. -/
def Tapes.moveBy (τ : Tapes) (k : Fin 3) (d : ℤ) : Tapes :=
  ⟨Function.update τ.heads k (τ.heads k + d), τ.tapes⟩

/-- The cell under head `k` set to `x`. -/
def Tapes.write (τ : Tapes) (k : Fin 3) (x : Symbol) : Tapes :=
  ⟨τ.heads, Function.update τ.tapes k (Function.update (τ.tapes k) (τ.heads k) x)⟩

namespace Tapes

variable (τ : Tapes) (k j : Fin 3) (h h' d d' : ℤ) (f f' : ℤ → Symbol) (x y : Symbol)

@[simp] theorem set_heads : (τ.set k h f).heads = Function.update τ.heads k h := rfl
@[simp] theorem set_tapes : (τ.set k h f).tapes = Function.update τ.tapes k f := rfl
@[simp] theorem moveBy_heads :
    (τ.moveBy k d).heads = Function.update τ.heads k (τ.heads k + d) := rfl
@[simp] theorem moveBy_tapes : (τ.moveBy k d).tapes = τ.tapes := rfl
@[simp] theorem write_heads : (τ.write k x).heads = τ.heads := rfl
@[simp] theorem write_tapes : (τ.write k x).tapes =
    Function.update τ.tapes k (Function.update (τ.tapes k) (τ.heads k) x) := rfl

theorem set_heads_same : (τ.set k h f).heads k = h := by simp
theorem set_tapes_same : (τ.set k h f).tapes k = f := by simp
theorem set_heads_of_ne {k j : Fin 3} (hjk : j ≠ k) : (τ.set k h f).heads j = τ.heads j := by
  simp [hjk]
theorem set_tapes_of_ne {k j : Fin 3} (hjk : j ≠ k) : (τ.set k h f).tapes j = τ.tapes j := by
  simp [hjk]
theorem moveBy_heads_same : (τ.moveBy k d).heads k = τ.heads k + d := by simp
theorem moveBy_heads_of_ne {k j : Fin 3} (hjk : j ≠ k) : (τ.moveBy k d).heads j = τ.heads j := by
  simp [hjk]
theorem write_tapes_same :
    (τ.write k x).tapes k = Function.update (τ.tapes k) (τ.heads k) x := by simp
theorem write_tapes_at : (τ.write k x).tapes k (τ.heads k) = x := by simp
theorem write_tapes_of_ne {k j : Fin 3} (hjk : j ≠ k) : (τ.write k x).tapes j = τ.tapes j := by
  simp [hjk]

@[simp] theorem set_self : τ.set k (τ.heads k) (τ.tapes k) = τ := by
  apply Tapes.ext <;> simp
@[simp] theorem set_set : (τ.set k h f).set k h' f' = τ.set k h' f' := by
  apply Tapes.ext <;> simp
theorem set_comm {k j : Fin 3} (hjk : j ≠ k) :
    (τ.set k h f).set j h' f' = (τ.set j h' f').set k h f := by
  apply Tapes.ext <;> simp [Function.update_comm hjk]

theorem moveBy_eq_set : τ.moveBy k d = τ.set k (τ.heads k + d) (τ.tapes k) := by
  apply Tapes.ext <;> simp
theorem write_eq_set :
    τ.write k x = τ.set k (τ.heads k) (Function.update (τ.tapes k) (τ.heads k) x) := by
  apply Tapes.ext <;> simp

@[simp] theorem set_moveBy : (τ.set k h f).moveBy k d = τ.set k (h + d) f := by
  apply Tapes.ext <;> simp
@[simp] theorem set_write : (τ.set k h f).write k x = τ.set k h (Function.update f h x) := by
  apply Tapes.ext <;> simp

@[simp] theorem moveBy_zero : τ.moveBy k 0 = τ := by
  apply Tapes.ext <;> simp
@[simp] theorem moveBy_moveBy : (τ.moveBy k d).moveBy k d' = τ.moveBy k (d + d') := by
  apply Tapes.ext <;> simp [add_assoc]
theorem moveBy_comm {k j : Fin 3} (hjk : j ≠ k) :
    (τ.moveBy k d).moveBy j d' = (τ.moveBy j d').moveBy k d := by
  apply Tapes.ext
  · simp [hjk, hjk.symm, Function.update_comm hjk]
  · simp
@[simp] theorem write_write : (τ.write k x).write k y = τ.write k y := by
  apply Tapes.ext <;> simp
theorem write_comm {k j : Fin 3} (hjk : j ≠ k) :
    (τ.write k x).write j y = (τ.write j y).write k x := by
  apply Tapes.ext
  · simp
  · simp [hjk, hjk.symm, Function.update_comm hjk]
theorem write_moveBy_comm {k j : Fin 3} (hjk : j ≠ k) :
    (τ.write k x).moveBy j d = (τ.moveBy j d).write k x := by
  apply Tapes.ext <;> simp [hjk.symm]
@[simp] theorem write_self : τ.write k (τ.tapes k (τ.heads k)) = τ := by
  apply Tapes.ext <;> simp

/-- A written cell that is immediately moved away from, as a `set`. -/
theorem write_moveBy_eq_set : (τ.write k x).moveBy k d =
    τ.set k (τ.heads k + d) (Function.update (τ.tapes k) (τ.heads k) x) := by
  apply Tapes.ext <;> simp

end Tapes

/-! ### Scanned symbols and tests -/

@[simp] theorem Tapes.scan_get (τ : Tapes) (k : Fin 3) : τ.scan.get k = τ.tapes k (τ.heads k) := by
  fin_cases k <;> rfl
@[simp] theorem Tapes.scan_a (τ : Tapes) : τ.scan.a = τ.tapes 0 (τ.heads 0) := rfl
@[simp] theorem Tapes.scan_b (τ : Tapes) : τ.scan.b = τ.tapes 1 (τ.heads 1) := rfl
@[simp] theorem Tapes.scan_c (τ : Tapes) : τ.scan.c = τ.tapes 2 (τ.heads 2) := rfl

namespace Mc

@[simp] theorem is_scan (k : Fin 3) (x : Symbol) (τ : Tapes) :
    is k x τ.scan = decide (τ.tapes k (τ.heads k) = x) := by simp [is]
@[simp] theorem isnt_scan (k : Fin 3) (x : Symbol) (τ : Tapes) :
    isnt k x τ.scan = decide (τ.tapes k (τ.heads k) ≠ x) := by simp [isnt]

theorem is_scan_true {k : Fin 3} {x : Symbol} {τ : Tapes} :
    is k x τ.scan = true ↔ τ.tapes k (τ.heads k) = x := by simp
theorem is_scan_false {k : Fin 3} {x : Symbol} {τ : Tapes} :
    is k x τ.scan = false ↔ τ.tapes k (τ.heads k) ≠ x := by simp
theorem isnt_scan_true {k : Fin 3} {x : Symbol} {τ : Tapes} :
    isnt k x τ.scan = true ↔ τ.tapes k (τ.heads k) ≠ x := by simp
theorem isnt_scan_false {k : Fin 3} {x : Symbol} {τ : Tapes} :
    isnt k x τ.scan = false ↔ τ.tapes k (τ.heads k) = x := by simp

end Mc

/-! ### `Tapes.apply` for the helper actions -/

@[simp] theorem Move.offset_left : Move.left.offset = -1 := rfl
@[simp] theorem Move.offset_stay : Move.stay.offset = 0 := rfl
@[simp] theorem Move.offset_right : Move.right.offset = 1 := rfl

private theorem ite_eq_apply {β : Type} (g : ℤ → β) (p h : ℤ) :
    (if p = h then g h else g p) = g p := by
  split_ifs with e <;> simp [e]

/-- Every action is three writes followed by three moves. -/
theorem Tapes.apply_eq (τ : Tapes) (a : Act) :
    τ.apply a = ((((((τ.write 0 a.w0).write 1 a.w1).write 2 a.w2).moveBy 0 a.m0.offset).moveBy 1
      a.m1.offset).moveBy 2 a.m2.offset) := by
  apply Tapes.ext
  · funext k; fin_cases k <;> simp [Tapes.apply, Act.move]
  · funext k p; fin_cases k <;> simp [Tapes.apply, Act.write, Function.update_apply]

-- `Tapes.apply_noop : τ.apply (Act.noop τ.scan) = τ` is in `MicroCompile`.

theorem Tapes.apply_mv (τ : Tapes) (k : Fin 3) (m : Move) :
    τ.apply ((Act.noop τ.scan).setM k m) = τ.moveBy k m.offset := by
  apply Tapes.ext
  · funext j; fin_cases k <;> fin_cases j <;> simp [Tapes.apply, Act.move, Act.noop, Act.setM]
  · funext j p
    fin_cases k <;> fin_cases j <;>
      simp [Tapes.apply, Act.write, Act.noop, Act.setM, ite_eq_apply]

theorem Tapes.apply_wr (τ : Tapes) (k : Fin 3) (x : Symbol) :
    τ.apply ((Act.noop τ.scan).setW k x) = τ.write k x := by
  apply Tapes.ext
  · funext j; fin_cases k <;> fin_cases j <;> simp [Tapes.apply, Act.move, Act.noop, Act.setW]
  · funext j p
    fin_cases k <;> fin_cases j <;>
      simp [Tapes.apply, Act.write, Act.noop, Act.setW, ite_eq_apply, Function.update_apply]

theorem Tapes.apply_wrmv (τ : Tapes) (k : Fin 3) (x : Symbol) (m : Move) :
    τ.apply (((Act.noop τ.scan).setW k x).setM k m) = (τ.write k x).moveBy k m.offset := by
  apply Tapes.ext
  · funext j
    fin_cases k <;> fin_cases j <;> simp [Tapes.apply, Act.move, Act.noop, Act.setW, Act.setM]
  · funext j p
    fin_cases k <;> fin_cases j <;>
      simp [Tapes.apply, Act.write, Act.noop, Act.setW, Act.setM, ite_eq_apply,
        Function.update_apply]

theorem Tapes.apply_mv2 (τ : Tapes) {k₁ k₂ : Fin 3} (hk : k₁ ≠ k₂) (m₁ m₂ : Move) :
    τ.apply (((Act.noop τ.scan).setM k₁ m₁).setM k₂ m₂) =
      (τ.moveBy k₁ m₁.offset).moveBy k₂ m₂.offset := by
  apply Tapes.ext
  · funext j
    fin_cases k₁ <;> fin_cases k₂ <;> first
      | exact absurd rfl hk
      | (fin_cases j <;> simp [Tapes.apply, Act.move, Act.noop, Act.setM])
  · funext j p
    fin_cases k₁ <;> fin_cases k₂ <;> first
      | exact absurd rfl hk
      | (fin_cases j <;> simp [Tapes.apply, Act.write, Act.noop, Act.setM, ite_eq_apply])

theorem Tapes.apply_cp (τ : Tapes) {src dst : Fin 3} (hk : src ≠ dst) (ms md : Move) :
    τ.apply ((((Act.noop τ.scan).setW dst (τ.scan.get src)).setM src ms).setM dst md) =
      ((τ.write dst (τ.tapes src (τ.heads src))).moveBy src ms.offset).moveBy dst md.offset := by
  apply Tapes.ext
  · funext j
    fin_cases src <;> fin_cases dst <;> first
      | exact absurd rfl hk
      | (fin_cases j <;> simp [Tapes.apply, Act.move, Act.noop, Act.setM, Act.setW])
  · funext j p
    fin_cases src <;> fin_cases dst <;> first
      | exact absurd rfl hk
      | (fin_cases j <;>
          simp [Tapes.apply, Act.write, Act.noop, Act.setM, Act.setW, ite_eq_apply, Sym3.get,
            Function.update_apply])

theorem Tapes.apply_cpErase (τ : Tapes) {src dst : Fin 3} (hk : src ≠ dst) (ms md : Move) :
    τ.apply (((((Act.noop τ.scan).setW dst (τ.scan.get src)).setW src .blank).setM src ms).setM
        dst md) =
      (((τ.write dst (τ.tapes src (τ.heads src))).write src .blank).moveBy src ms.offset).moveBy
        dst md.offset := by
  apply Tapes.ext
  · funext j
    fin_cases src <;> fin_cases dst <;> first
      | exact absurd rfl hk
      | (fin_cases j <;> simp [Tapes.apply, Act.move, Act.noop, Act.setM, Act.setW])
  · funext j p
    fin_cases src <;> fin_cases dst <;> first
      | exact absurd rfl hk
      | (fin_cases j <;>
          simp [Tapes.apply, Act.write, Act.noop, Act.setM, Act.setW, ite_eq_apply, Sym3.get,
            Function.update_apply])

/-- The three-tape writer used by `writeAll`. -/
theorem Tapes.apply_writer (τ : Tapes) (a b c : Symbol) :
    τ.apply ⟨a, b, c, .right, .right, .right⟩ =
      ((((((τ.write 0 a).write 1 b).write 2 c).moveBy 0 1).moveBy 1 1).moveBy 2 1) := by
  rw [Tapes.apply_eq]; rfl

/-! ## 2. Exact `MExec` facts -/

/-- Transport an execution along equalities of the final tapes and step count. -/
theorem MExec.congr {s : MStmt} {τ τ₁ τ₂ : Tapes} {t₁ t₂ : ℕ} (h : MExec s τ τ₁ t₁)
    (hτ : τ₁ = τ₂) (ht : t₁ = t₂) : MExec s τ τ₂ t₂ := by
  subst hτ; subst ht; exact h

/-- Execution within a step budget. -/
def MExecLe (s : MStmt) (τ τ' : Tapes) (n : ℕ) : Prop := ∃ t, MExec s τ τ' t ∧ t ≤ n

theorem MExec.le {s : MStmt} {τ τ' : Tapes} {t n : ℕ} (h : MExec s τ τ' t) (hn : t ≤ n) :
    MExecLe s τ τ' n := ⟨t, h, hn⟩

theorem MExecLe.mono {s : MStmt} {τ τ' : Tapes} {n m : ℕ} (h : MExecLe s τ τ' n) (hm : n ≤ m) :
    MExecLe s τ τ' m := by
  obtain ⟨t, h, ht⟩ := h; exact ⟨t, h, ht.trans hm⟩

theorem MExecLe.seq {a b : MStmt} {τ τ₁ τ₂ : Tapes} {n₁ n₂ : ℕ} (h₁ : MExecLe a τ τ₁ n₁)
    (h₂ : MExecLe b τ₁ τ₂ n₂) : MExecLe (a ;; b) τ τ₂ (n₁ + n₂) := by
  obtain ⟨t₁, h₁, ht₁⟩ := h₁; obtain ⟨t₂, h₂, ht₂⟩ := h₂
  exact ⟨t₁ + t₂, MExec.seq h₁ h₂, by omega⟩

theorem MExecLe.congr {s : MStmt} {τ τ₁ τ₂ : Tapes} {n : ℕ} (h : MExecLe s τ τ₁ n)
    (hτ : τ₁ = τ₂) : MExecLe s τ τ₂ n := by subst hτ; exact h

namespace Mc

theorem exec_nop (τ : Tapes) : MExec nop τ τ 1 :=
  (MExec.act Act.noop τ).congr τ.apply_noop rfl

theorem exec_mv (τ : Tapes) (k : Fin 3) (m : Move) : MExec (mv k m) τ (τ.moveBy k m.offset) 1 :=
  (MExec.act (fun s => (Act.noop s).setM k m) τ).congr (τ.apply_mv k m) rfl

theorem exec_mv_left (τ : Tapes) (k : Fin 3) : MExec (mv k L) τ (τ.moveBy k (-1)) 1 :=
  exec_mv τ k L

theorem exec_mv_right (τ : Tapes) (k : Fin 3) : MExec (mv k Rt) τ (τ.moveBy k 1) 1 :=
  exec_mv τ k Rt

theorem exec_wr (τ : Tapes) (k : Fin 3) (x : Symbol) : MExec (wr k x) τ (τ.write k x) 1 :=
  (MExec.act (fun s => (Act.noop s).setW k x) τ).congr (τ.apply_wr k x) rfl

theorem exec_wrmv (τ : Tapes) (k : Fin 3) (x : Symbol) (m : Move) :
    MExec (wrmv k x m) τ ((τ.write k x).moveBy k m.offset) 1 :=
  (MExec.act (fun s => ((Act.noop s).setW k x).setM k m) τ).congr (τ.apply_wrmv k x m) rfl

theorem exec_mv2 (τ : Tapes) {k₁ k₂ : Fin 3} (hk : k₁ ≠ k₂) (m₁ m₂ : Move) :
    MExec (mv2 k₁ m₁ k₂ m₂) τ ((τ.moveBy k₁ m₁.offset).moveBy k₂ m₂.offset) 1 :=
  (MExec.act (fun s => ((Act.noop s).setM k₁ m₁).setM k₂ m₂) τ).congr (τ.apply_mv2 hk m₁ m₂) rfl

theorem exec_cp (τ : Tapes) {src dst : Fin 3} (hk : src ≠ dst) (ms md : Move) :
    MExec (cp src dst ms md) τ
      (((τ.write dst (τ.tapes src (τ.heads src))).moveBy src ms.offset).moveBy dst md.offset) 1 :=
  (MExec.act (fun s => (((Act.noop s).setW dst (s.get src)).setM src ms).setM dst md) τ).congr
    (τ.apply_cp hk ms md) rfl

theorem exec_cpErase (τ : Tapes) {src dst : Fin 3} (hk : src ≠ dst) (ms md : Move) :
    MExec (cpErase src dst ms md) τ
      ((((τ.write dst (τ.tapes src (τ.heads src))).write src .blank).moveBy src ms.offset).moveBy
        dst md.offset) 1 :=
  (MExec.act
    (fun s => ((((Act.noop s).setW dst (s.get src)).setW src bl).setM src ms).setM dst md) τ).congr
    (τ.apply_cpErase hk ms md) rfl

/-- One step of `writeAll`'s explicit three-tape writer. -/
theorem exec_writer (τ : Tapes) (a b c : Symbol) :
    MExec (.act fun _ => ⟨a, b, c, .right, .right, .right⟩) τ
      ((((((τ.write 0 a).write 1 b).write 2 c).moveBy 0 1).moveBy 1 1).moveBy 2 1) 1 :=
  (MExec.act (fun _ => ⟨a, b, c, .right, .right, .right⟩) τ).congr (τ.apply_writer a b c) rfl

/-! ### Tests -/

theorem exec_ite_is_pos {k : Fin 3} {x : Symbol} {a b : MStmt} {τ τ' : Tapes} {t : ℕ}
    (h : τ.tapes k (τ.heads k) = x) (ha : MExec a τ τ' t) :
    MExec (.ite (is k x) a b) τ τ' (t + 1) :=
  MExec.ite_true (is_scan_true.2 h) ha

theorem exec_ite_is_neg {k : Fin 3} {x : Symbol} {a b : MStmt} {τ τ' : Tapes} {t : ℕ}
    (h : τ.tapes k (τ.heads k) ≠ x) (hb : MExec b τ τ' t) :
    MExec (.ite (is k x) a b) τ τ' (t + 1) :=
  MExec.ite_false (is_scan_false.2 h) hb

theorem exec_ite_isnt_pos {k : Fin 3} {x : Symbol} {a b : MStmt} {τ τ' : Tapes} {t : ℕ}
    (h : τ.tapes k (τ.heads k) ≠ x) (ha : MExec a τ τ' t) :
    MExec (.ite (isnt k x) a b) τ τ' (t + 1) :=
  MExec.ite_true (isnt_scan_true.2 h) ha

theorem exec_ite_isnt_neg {k : Fin 3} {x : Symbol} {a b : MStmt} {τ τ' : Tapes} {t : ℕ}
    (h : τ.tapes k (τ.heads k) = x) (hb : MExec b τ τ' t) :
    MExec (.ite (isnt k x) a b) τ τ' (t + 1) :=
  MExec.ite_false (isnt_scan_false.2 h) hb

theorem exec_while_is_done {k : Fin 3} {x : Symbol} {body : MStmt} {τ : Tapes}
    (h : τ.tapes k (τ.heads k) ≠ x) : MExec (.while (is k x) body) τ τ 1 :=
  MExec.while_done (is_scan_false.2 h)

theorem exec_while_is_step {k : Fin 3} {x : Symbol} {body : MStmt} {τ τ₁ τ₂ : Tapes} {t₁ t₂ : ℕ}
    (h : τ.tapes k (τ.heads k) = x) (hb : MExec body τ τ₁ t₁)
    (hw : MExec (.while (is k x) body) τ₁ τ₂ t₂) :
    MExec (.while (is k x) body) τ τ₂ (t₁ + t₂ + 1) :=
  MExec.while_step (is_scan_true.2 h) hb hw

theorem exec_while_isnt_done {k : Fin 3} {x : Symbol} {body : MStmt} {τ : Tapes}
    (h : τ.tapes k (τ.heads k) = x) : MExec (.while (isnt k x) body) τ τ 1 :=
  MExec.while_done (isnt_scan_false.2 h)

theorem exec_while_isnt_step {k : Fin 3} {x : Symbol} {body : MStmt} {τ τ₁ τ₂ : Tapes}
    {t₁ t₂ : ℕ} (h : τ.tapes k (τ.heads k) ≠ x) (hb : MExec body τ τ₁ t₁)
    (hw : MExec (.while (isnt k x) body) τ₁ τ₂ t₂) :
    MExec (.while (isnt k x) body) τ τ₂ (t₁ + t₂ + 1) :=
  MExec.while_step (isnt_scan_true.2 h) hb hw

/-- Generic loop rule. `I n τ`: the invariant holds with `n` iterations to go.
Every iteration costs exactly `c` steps, so the loop takes `n * (c + 1) + 1`. -/
theorem exec_while_inv {p : Sym3 → Bool} {body : MStmt} (I : ℕ → Tapes → Prop) (c : ℕ)
    (hstep : ∀ n τ, I (n + 1) τ → p τ.scan = true ∧ ∃ τ', MExec body τ τ' c ∧ I n τ')
    (hdone : ∀ τ, I 0 τ → p τ.scan = false) :
    ∀ n τ, I n τ → ∃ τ', MExec (.while p body) τ τ' (n * (c + 1) + 1) ∧ I 0 τ'
  | 0, τ, h => ⟨τ, (MExec.while_done (hdone τ h)).congr rfl (by omega), h⟩
  | n + 1, τ, h => by
    obtain ⟨hp, τ₁, hb, hI⟩ := hstep n τ h
    obtain ⟨τ₂, hw, hI₂⟩ := exec_while_inv I c hstep hdone n τ₁ hI
    exact ⟨τ₂, (MExec.while_step hp hb hw).congr rfl (by ring), hI₂⟩

/-- Generic loop rule with a per-iteration step bound `c`. -/
theorem exec_while_inv_le {p : Sym3 → Bool} {body : MStmt} (I : ℕ → Tapes → Prop) (c : ℕ)
    (hstep : ∀ n τ, I (n + 1) τ → p τ.scan = true ∧ ∃ τ', MExecLe body τ τ' c ∧ I n τ')
    (hdone : ∀ τ, I 0 τ → p τ.scan = false) :
    ∀ n τ, I n τ → ∃ τ', MExecLe (.while p body) τ τ' (n * (c + 1) + 1) ∧ I 0 τ'
  | 0, τ, h => ⟨τ, (MExec.while_done (hdone τ h)).le (by omega), h⟩
  | n + 1, τ, h => by
    obtain ⟨hp, τ₁, ⟨t₁, hb, ht₁⟩, hI⟩ := hstep n τ h
    obtain ⟨τ₂, ⟨t₂, hw, ht₂⟩, hI₂⟩ := exec_while_inv_le I c hstep hdone n τ₁ hI
    refine ⟨τ₂, (MExec.while_step hp hb hw).le ?_, hI₂⟩
    have : (n + 1) * (c + 1) + 1 = n * (c + 1) + 1 + c + 1 := by ring
    omega

/-! ### `seqN` -/

@[simp] theorem seqN_zero (s : MStmt) : seqN 0 s = nop := rfl
@[simp] theorem seqN_one (s : MStmt) : seqN 1 s = s := rfl
theorem seqN_succ_succ (n : ℕ) (s : MStmt) : seqN (n + 2) s = (s ;; seqN (n + 1) s) := rfl

/-- General unfolding of `seqN`: one more copy in front. -/
theorem exec_seqN_succ {s : MStmt} {n : ℕ} {τ τ₁ τ₂ : Tapes} {t₁ t₂ : ℕ} (h₁ : MExec s τ τ₁ t₁)
    (h₂ : MExec (seqN (n + 1) s) τ₁ τ₂ t₂) : MExec (seqN (n + 2) s) τ τ₂ (t₁ + t₂) :=
  MExec.seq h₁ h₂

/-- If `s` always acts as the function `g` in `c` steps, `seqN (n+1) s` iterates it. -/
theorem exec_seqN_iter {s : MStmt} {g : Tapes → Tapes} {c : ℕ} (hs : ∀ τ, MExec s τ (g τ) c) :
    ∀ (n : ℕ) (τ : Tapes), MExec (seqN (n + 1) s) τ (g^[n + 1] τ) ((n + 1) * c)
  | 0, τ => (hs τ).congr rfl (by omega)
  | n + 1, τ =>
    (MExec.seq (hs τ) (exec_seqN_iter hs n (g τ))).congr (by simp [Function.iterate_succ_apply])
      (by ring)

/-- `seqN n (mv k m)` moves head `k` by `n` cells in `n` steps (`n ≥ 1`). -/
theorem exec_seqN_mv (k : Fin 3) (m : Move) :
    ∀ (n : ℕ) (τ : Tapes), 1 ≤ n → MExec (seqN n (mv k m)) τ (τ.moveBy k (n * m.offset)) n
  | 0, _, h => absurd h (by omega)
  | 1, τ, _ => (exec_mv τ k m).congr (by simp) rfl
  | n + 2, τ, _ =>
    (MExec.seq (exec_mv τ k m) (exec_seqN_mv k m (n + 1) _ (by omega))).congr
      (by simp only [Tapes.moveBy_moveBy]; congr 1; push_cast; ring) (by omega)

theorem exec_seqN_mv_right (k : Fin 3) (n : ℕ) (τ : Tapes) (hn : 1 ≤ n) :
    MExec (seqN n (mv k Rt)) τ (τ.moveBy k n) n :=
  (exec_seqN_mv k Rt n τ hn).congr (by simp) rfl

theorem exec_seqN_mv_left (k : Fin 3) (n : ℕ) (τ : Tapes) (hn : 1 ≤ n) :
    MExec (seqN n (mv k L)) τ (τ.moveBy k (-n)) n :=
  (exec_seqN_mv k L n τ hn).congr (by simp) rfl

/-! ## 3. Scanning loops -/

/-- `scanTo k m`: over `j` nonblank cells in direction `m`, ending on a blank. -/
theorem exec_scanTo (k : Fin 3) (m : Move) :
    ∀ (j : ℕ) (τ : Tapes),
      (∀ i : ℕ, i < j → τ.tapes k (τ.heads k + i * m.offset) ≠ .blank) →
      τ.tapes k (τ.heads k + j * m.offset) = .blank →
      MExec (scanTo k m) τ (τ.moveBy k (j * m.offset)) (2 * j + 1)
  | 0, τ, _, hb =>
    (exec_while_isnt_done (body := mv k m) (by simpa using hb)).congr (by simp) rfl
  | j + 1, τ, hnb, hb => by
    have h0 : τ.tapes k (τ.heads k) ≠ .blank := by simpa using hnb 0 (by omega)
    have ih := exec_scanTo k m j (τ.moveBy k m.offset)
      (fun i hi => by
        have := hnb (i + 1) (by omega)
        simpa [add_mul, add_assoc, add_comm, add_left_comm] using this)
      (by simpa [add_mul, add_assoc, add_comm, add_left_comm] using hb)
    refine (exec_while_isnt_step h0 (exec_mv τ k m) ih).congr ?_ (by omega)
    simp only [Tapes.moveBy_moveBy]; congr 1; push_cast; ring

/-- `skipBl k m`: over `j` blank cells in direction `m`, ending on a nonblank. -/
theorem exec_skipBl (k : Fin 3) (m : Move) :
    ∀ (j : ℕ) (τ : Tapes),
      (∀ i : ℕ, i < j → τ.tapes k (τ.heads k + i * m.offset) = .blank) →
      τ.tapes k (τ.heads k + j * m.offset) ≠ .blank →
      MExec (skipBl k m) τ (τ.moveBy k (j * m.offset)) (2 * j + 1)
  | 0, τ, _, hb =>
    (exec_while_is_done (body := mv k m) (by simpa using hb)).congr (by simp) rfl
  | j + 1, τ, hnb, hb => by
    have h0 : τ.tapes k (τ.heads k) = .blank := by simpa using hnb 0 (by omega)
    have ih := exec_skipBl k m j (τ.moveBy k m.offset)
      (fun i hi => by
        have := hnb (i + 1) (by omega)
        simpa [add_mul, add_assoc, add_comm, add_left_comm] using this)
      (by simpa [add_mul, add_assoc, add_comm, add_left_comm] using hb)
    refine (exec_while_is_step h0 (exec_mv τ k m) ih).congr ?_ (by omega)
    simp only [Tapes.moveBy_moveBy]; congr 1; push_cast; ring

theorem exec_scanTo_right {k : Fin 3} {τ : Tapes} {j : ℕ}
    (hnb : ∀ i : ℕ, i < j → τ.tapes k (τ.heads k + i) ≠ .blank)
    (hb : τ.tapes k (τ.heads k + j) = .blank) :
    MExec (scanTo k Rt) τ (τ.moveBy k j) (2 * j + 1) :=
  (exec_scanTo k Rt j τ (by simpa using hnb) (by simpa using hb)).congr (by simp) rfl

theorem exec_scanTo_left {k : Fin 3} {τ : Tapes} {j : ℕ}
    (hnb : ∀ i : ℕ, i < j → τ.tapes k (τ.heads k - i) ≠ .blank)
    (hb : τ.tapes k (τ.heads k - j) = .blank) :
    MExec (scanTo k L) τ (τ.moveBy k (-j)) (2 * j + 1) :=
  (exec_scanTo k L j τ (by simpa [sub_eq_add_neg] using hnb)
    (by simpa [sub_eq_add_neg] using hb)).congr (by simp) rfl

theorem exec_skipBl_right {k : Fin 3} {τ : Tapes} {j : ℕ}
    (hbl : ∀ i : ℕ, i < j → τ.tapes k (τ.heads k + i) = .blank)
    (hnb : τ.tapes k (τ.heads k + j) ≠ .blank) :
    MExec (skipBl k Rt) τ (τ.moveBy k j) (2 * j + 1) :=
  (exec_skipBl k Rt j τ (by simpa using hbl) (by simpa using hnb)).congr (by simp) rfl

theorem exec_skipBl_left {k : Fin 3} {τ : Tapes} {j : ℕ}
    (hbl : ∀ i : ℕ, i < j → τ.tapes k (τ.heads k - i) = .blank)
    (hnb : τ.tapes k (τ.heads k - j) ≠ .blank) :
    MExec (skipBl k L) τ (τ.moveBy k (-j)) (2 * j + 1) :=
  (exec_skipBl k L j τ (by simpa [sub_eq_add_neg] using hbl)
    (by simpa [sub_eq_add_neg] using hnb)).congr (by simp) rfl

/-- Positional forms: the caller names the head position `h` and the tape `f`. -/
theorem exec_scanTo_right' {k : Fin 3} {τ : Tapes} {h : ℤ} {f : ℤ → Symbol} {j : ℕ}
    (hh : τ.heads k = h) (hf : τ.tapes k = f)
    (hnb : ∀ i : ℕ, i < j → f (h + i) ≠ .blank) (hb : f (h + j) = .blank) :
    MExec (scanTo k Rt) τ (τ.set k (h + j) f) (2 * j + 1) := by
  subst hh; subst hf
  exact (exec_scanTo_right hnb hb).congr (τ.moveBy_eq_set k _) rfl

theorem exec_scanTo_left' {k : Fin 3} {τ : Tapes} {h : ℤ} {f : ℤ → Symbol} {j : ℕ}
    (hh : τ.heads k = h) (hf : τ.tapes k = f)
    (hnb : ∀ i : ℕ, i < j → f (h - i) ≠ .blank) (hb : f (h - j) = .blank) :
    MExec (scanTo k L) τ (τ.set k (h - j) f) (2 * j + 1) := by
  subst hh; subst hf
  exact (exec_scanTo_left hnb hb).congr ((τ.moveBy_eq_set k _).trans (by rw [sub_eq_add_neg])) rfl

theorem exec_skipBl_right' {k : Fin 3} {τ : Tapes} {h : ℤ} {f : ℤ → Symbol} {j : ℕ}
    (hh : τ.heads k = h) (hf : τ.tapes k = f)
    (hbl : ∀ i : ℕ, i < j → f (h + i) = .blank) (hnb : f (h + j) ≠ .blank) :
    MExec (skipBl k Rt) τ (τ.set k (h + j) f) (2 * j + 1) := by
  subst hh; subst hf
  exact (exec_skipBl_right hbl hnb).congr (τ.moveBy_eq_set k _) rfl

theorem exec_skipBl_left' {k : Fin 3} {τ : Tapes} {h : ℤ} {f : ℤ → Symbol} {j : ℕ}
    (hh : τ.heads k = h) (hf : τ.tapes k = f)
    (hbl : ∀ i : ℕ, i < j → f (h - i) = .blank) (hnb : f (h - j) ≠ .blank) :
    MExec (skipBl k L) τ (τ.set k (h - j) f) (2 * j + 1) := by
  subst hh; subst hf
  exact (exec_skipBl_left hbl hnb).congr ((τ.moveBy_eq_set k _).trans (by rw [sub_eq_add_neg])) rfl

/-! ### Set-normal form

In a straight-line fragment working on one tape `k`, keep every intermediate state in
the form `τ.set k h f` (head position `h`, contents `f`). The primed lemmas enter this
form from an arbitrary `τ`; the `_at` lemmas stay in it. -/

theorem exec_mv' {τ : Tapes} {k : Fin 3} {h : ℤ} {f : ℤ → Symbol} (hh : τ.heads k = h)
    (hf : τ.tapes k = f) (m : Move) : MExec (mv k m) τ (τ.set k (h + m.offset) f) 1 := by
  subst hh; subst hf; exact (exec_mv τ k m).congr (τ.moveBy_eq_set k _) rfl

theorem exec_wr' {τ : Tapes} {k : Fin 3} {h : ℤ} {f : ℤ → Symbol} (hh : τ.heads k = h)
    (hf : τ.tapes k = f) (x : Symbol) :
    MExec (wr k x) τ (τ.set k h (Function.update f h x)) 1 := by
  subst hh; subst hf; exact (exec_wr τ k x).congr (τ.write_eq_set k x) rfl

theorem exec_wrmv' {τ : Tapes} {k : Fin 3} {h : ℤ} {f : ℤ → Symbol} (hh : τ.heads k = h)
    (hf : τ.tapes k = f) (x : Symbol) (m : Move) :
    MExec (wrmv k x m) τ (τ.set k (h + m.offset) (Function.update f h x)) 1 := by
  subst hh; subst hf; exact (exec_wrmv τ k x m).congr (τ.write_moveBy_eq_set k _ x) rfl

theorem exec_mvL_at (τ : Tapes) (k : Fin 3) (h : ℤ) (f : ℤ → Symbol) :
    MExec (mv k L) (τ.set k h f) (τ.set k (h - 1) f) 1 :=
  (exec_mv' (τ := τ.set k h f) (h := h) (f := f) (by simp) (by simp) L).congr (by simp [sub_eq_add_neg]) rfl

theorem exec_mvR_at (τ : Tapes) (k : Fin 3) (h : ℤ) (f : ℤ → Symbol) :
    MExec (mv k Rt) (τ.set k h f) (τ.set k (h + 1) f) 1 :=
  (exec_mv' (τ := τ.set k h f) (h := h) (f := f) (by simp) (by simp) Rt).congr (by simp) rfl

theorem exec_wr_at (τ : Tapes) (k : Fin 3) (h : ℤ) (f : ℤ → Symbol) (x : Symbol) :
    MExec (wr k x) (τ.set k h f) (τ.set k h (Function.update f h x)) 1 :=
  (exec_wr' (τ := τ.set k h f) (h := h) (f := f) (by simp) (by simp) x).congr (by simp) rfl

theorem exec_wrmvL_at (τ : Tapes) (k : Fin 3) (h : ℤ) (f : ℤ → Symbol) (x : Symbol) :
    MExec (wrmv k x L) (τ.set k h f) (τ.set k (h - 1) (Function.update f h x)) 1 :=
  (exec_wrmv' (τ := τ.set k h f) (h := h) (f := f) (by simp) (by simp) x L).congr (by simp [sub_eq_add_neg]) rfl

theorem exec_wrmvR_at (τ : Tapes) (k : Fin 3) (h : ℤ) (f : ℤ → Symbol) (x : Symbol) :
    MExec (wrmv k x Rt) (τ.set k h f) (τ.set k (h + 1) (Function.update f h x)) 1 :=
  (exec_wrmv' (τ := τ.set k h f) (h := h) (f := f) (by simp) (by simp) x Rt).congr (by simp) rfl

theorem exec_scanTo_right_at (τ : Tapes) (k : Fin 3) {h : ℤ} {f : ℤ → Symbol} {j : ℕ}
    (hnb : ∀ i : ℕ, i < j → f (h + i) ≠ .blank) (hb : f (h + j) = .blank) :
    MExec (scanTo k Rt) (τ.set k h f) (τ.set k (h + j) f) (2 * j + 1) :=
  (exec_scanTo_right' (τ := τ.set k h f) (h := h) (f := f) (by simp) (by simp) hnb hb).congr (by simp) rfl

theorem exec_scanTo_left_at (τ : Tapes) (k : Fin 3) {h : ℤ} {f : ℤ → Symbol} {j : ℕ}
    (hnb : ∀ i : ℕ, i < j → f (h - i) ≠ .blank) (hb : f (h - j) = .blank) :
    MExec (scanTo k L) (τ.set k h f) (τ.set k (h - j) f) (2 * j + 1) :=
  (exec_scanTo_left' (τ := τ.set k h f) (h := h) (f := f) (by simp) (by simp) hnb hb).congr (by simp) rfl

theorem exec_skipBl_right_at (τ : Tapes) (k : Fin 3) {h : ℤ} {f : ℤ → Symbol} {j : ℕ}
    (hbl : ∀ i : ℕ, i < j → f (h + i) = .blank) (hnb : f (h + j) ≠ .blank) :
    MExec (skipBl k Rt) (τ.set k h f) (τ.set k (h + j) f) (2 * j + 1) :=
  (exec_skipBl_right' (τ := τ.set k h f) (h := h) (f := f) (by simp) (by simp) hbl hnb).congr (by simp) rfl

theorem exec_skipBl_left_at (τ : Tapes) (k : Fin 3) {h : ℤ} {f : ℤ → Symbol} {j : ℕ}
    (hbl : ∀ i : ℕ, i < j → f (h - i) = .blank) (hnb : f (h - j) ≠ .blank) :
    MExec (skipBl k L) (τ.set k h f) (τ.set k (h - j) f) (2 * j + 1) :=
  (exec_skipBl_left' (τ := τ.set k h f) (h := h) (f := f) (by simp) (by simp) hbl hnb).congr (by simp) rfl

theorem exec_ite_is_pos_at {τ τ' : Tapes} {k : Fin 3} {h : ℤ} {f : ℤ → Symbol} {x : Symbol}
    {a b : MStmt} {t : ℕ} (hx : f h = x) (ha : MExec a (τ.set k h f) τ' t) :
    MExec (.ite (is k x) a b) (τ.set k h f) τ' (t + 1) :=
  exec_ite_is_pos (by simpa using hx) ha

theorem exec_ite_is_neg_at {τ τ' : Tapes} {k : Fin 3} {h : ℤ} {f : ℤ → Symbol} {x : Symbol}
    {a b : MStmt} {t : ℕ} (hx : f h ≠ x) (hb : MExec b (τ.set k h f) τ' t) :
    MExec (.ite (is k x) a b) (τ.set k h f) τ' (t + 1) :=
  exec_ite_is_neg (by simpa using hx) hb

theorem exec_ite_isnt_pos_at {τ τ' : Tapes} {k : Fin 3} {h : ℤ} {f : ℤ → Symbol} {x : Symbol}
    {a b : MStmt} {t : ℕ} (hx : f h ≠ x) (ha : MExec a (τ.set k h f) τ' t) :
    MExec (.ite (isnt k x) a b) (τ.set k h f) τ' (t + 1) :=
  exec_ite_isnt_pos (by simpa using hx) ha

theorem exec_ite_isnt_neg_at {τ τ' : Tapes} {k : Fin 3} {h : ℤ} {f : ℤ → Symbol} {x : Symbol}
    {a b : MStmt} {t : ℕ} (hx : f h = x) (hb : MExec b (τ.set k h f) τ' t) :
    MExec (.ite (isnt k x) a b) (τ.set k h f) τ' (t + 1) :=
  exec_ite_isnt_neg (by simpa using hx) hb

end Mc

/-! ### `Seg` / `SegL` -/

theorem Seg.get {f : ℤ → Symbol} {a : ℤ} {l : List Symbol} (h : Seg f a l) {i : ℕ}
    (hi : i < l.length) : f (a + i) = l[i] := h i hi

theorem SegL.get {f : ℤ → Symbol} {a : ℤ} {l : List Symbol} (h : SegL f a l) {i : ℕ}
    (hi : i < l.length) : f (a - i) = l[i] := h i hi

/-- Reading a `Seg` at an integer position. -/
theorem Seg.at {f : ℤ → Symbol} {a : ℤ} {l : List Symbol} (h : Seg f a l) {p : ℤ} (h₁ : a ≤ p)
    (h₂ : p < a + l.length) : f p = l[(p - a).toNat]'(by omega) := by
  have := h (p - a).toNat (by omega)
  rwa [show a + ((p - a).toNat : ℤ) = p by omega] at this

/-- Reading a `SegL` at an integer position. -/
theorem SegL.at {f : ℤ → Symbol} {a : ℤ} {l : List Symbol} (h : SegL f a l) {p : ℤ} (h₁ : p ≤ a)
    (h₂ : a - l.length < p) : f p = l[(a - p).toNat]'(by omega) := by
  have := h (a - p).toNat (by omega)
  rwa [show a - ((a - p).toNat : ℤ) = p by omega] at this

theorem Seg.ne_blank {f : ℤ → Symbol} {a : ℤ} {l : List Symbol} (h : Seg f a l)
    (hl : ∀ x ∈ l, x ≠ Symbol.blank) {i : ℕ} (hi : i < l.length) : f (a + i) ≠ .blank := by
  rw [h i hi]; exact hl _ (List.getElem_mem hi)

theorem SegL.ne_blank {f : ℤ → Symbol} {a : ℤ} {l : List Symbol} (h : SegL f a l)
    (hl : ∀ x ∈ l, x ≠ Symbol.blank) {i : ℕ} (hi : i < l.length) : f (a - i) ≠ .blank := by
  rw [h i hi]; exact hl _ (List.getElem_mem hi)

theorem Seg.congr {f g : ℤ → Symbol} {a : ℤ} {l : List Symbol} (h : Seg f a l)
    (hfg : ∀ p, a ≤ p → p < a + l.length → g p = f p) : Seg g a l := fun i hi => by
  rw [hfg _ (by omega) (by omega)]; exact h i hi

theorem SegL.congr {f g : ℤ → Symbol} {a : ℤ} {l : List Symbol} (h : SegL f a l)
    (hfg : ∀ p, p ≤ a → a - l.length < p → g p = f p) : SegL g a l := fun i hi => by
  rw [hfg _ (by omega) (by omega)]; exact h i hi

theorem Seg.nil (f : ℤ → Symbol) (a : ℤ) : Seg f a [] := fun i hi => by simp at hi
theorem SegL.nil (f : ℤ → Symbol) (a : ℤ) : SegL f a [] := fun i hi => by simp at hi

theorem seg_cons {f : ℤ → Symbol} {a : ℤ} {x : Symbol} {l : List Symbol} :
    Seg f a (x :: l) ↔ f a = x ∧ Seg f (a + 1) l := by
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have := h 0 (by simp)
      simpa using this
    · have := h (i + 1) (by simpa using hi)
      rw [show a + 1 + (i : ℤ) = a + ((i + 1 : ℕ) : ℤ) by push_cast; ring]
      simpa using this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h i (by simpa using hi)
      rw [show a + ((i + 1 : ℕ) : ℤ) = a + 1 + (i : ℤ) by push_cast; ring]
      simpa using this

theorem segL_cons {f : ℤ → Symbol} {a : ℤ} {x : Symbol} {l : List Symbol} :
    SegL f a (x :: l) ↔ f a = x ∧ SegL f (a - 1) l := by
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have := h 0 (by simp)
      simpa using this
    · have := h (i + 1) (by simpa using hi)
      rw [show a - 1 - (i : ℤ) = a - ((i + 1 : ℕ) : ℤ) by push_cast; ring]
      simpa using this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h i (by simpa using hi)
      rw [show a - ((i + 1 : ℕ) : ℤ) = a - 1 - (i : ℤ) by push_cast; ring]
      simpa using this

theorem seg_append {f : ℤ → Symbol} {a : ℤ} {l₁ l₂ : List Symbol} :
    Seg f a (l₁ ++ l₂) ↔ Seg f a l₁ ∧ Seg f (a + l₁.length) l₂ := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (l₁.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simp only [Nat.add_sub_cancel_left] at this
      rw [← this]; congr 1; push_cast; ring
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases hlt : i < l₁.length
    · rw [List.getElem_append_left hlt]; exact h₁ i hlt
    · rw [List.getElem_append_right (by omega)]
      have hi' : i - l₁.length < l₂.length := by simp at hi; omega
      rw [← h₂ (i - l₁.length) hi']; congr 1
      omega

theorem segL_append {f : ℤ → Symbol} {a : ℤ} {l₁ l₂ : List Symbol} :
    SegL f a (l₁ ++ l₂) ↔ SegL f a l₁ ∧ SegL f (a - l₁.length) l₂ := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (l₁.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simp only [Nat.add_sub_cancel_left] at this
      rw [← this]; congr 1; push_cast; ring
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases hlt : i < l₁.length
    · rw [List.getElem_append_left hlt]; exact h₁ i hlt
    · rw [List.getElem_append_right (by omega)]
      have hi' : i - l₁.length < l₂.length := by simp at hi; omega
      rw [← h₂ (i - l₁.length) hi']; congr 1
      omega

namespace Mc

/-- `scanTo k Rt` from cell `a + i` inside a blank-free `Seg` bounded by a blank. -/
theorem exec_scanTo_right_seg {k : Fin 3} {τ : Tapes} {a : ℤ} {l : List Symbol} {i : ℕ}
    (hs : Seg (τ.tapes k) a l) (hl : ∀ x ∈ l, x ≠ Symbol.blank)
    (hb : τ.tapes k (a + l.length) = .blank) (hh : τ.heads k = a + i) (hi : i ≤ l.length) :
    MExec (scanTo k Rt) τ (τ.set k (a + l.length) (τ.tapes k)) (2 * (l.length - i) + 1) := by
  refine (exec_scanTo_right' (j := l.length - i) hh rfl (fun n hn => ?_) ?_).congr ?_ rfl
  · have := hs.ne_blank hl (i := i + n) (by omega)
    rwa [show a + ((i + n : ℕ) : ℤ) = a + i + n by push_cast; ring] at this
  · rw [← hb]; congr 1; omega
  · congr 1; omega

/-- `scanTo k L` from cell `a - i` inside a blank-free `SegL` bounded by a blank. -/
theorem exec_scanTo_left_segL {k : Fin 3} {τ : Tapes} {a : ℤ} {l : List Symbol} {i : ℕ}
    (hs : SegL (τ.tapes k) a l) (hl : ∀ x ∈ l, x ≠ Symbol.blank)
    (hb : τ.tapes k (a - l.length) = .blank) (hh : τ.heads k = a - i) (hi : i ≤ l.length) :
    MExec (scanTo k L) τ (τ.set k (a - l.length) (τ.tapes k)) (2 * (l.length - i) + 1) := by
  refine (exec_scanTo_left' (j := l.length - i) hh rfl (fun n hn => ?_) ?_).congr ?_ rfl
  · have := hs.ne_blank hl (i := i + n) (by omega)
    rwa [show a - ((i + n : ℕ) : ℤ) = a - i - n by push_cast; ring] at this
  · rw [← hb]; congr 1; omega
  · congr 1; omega

/-- `scanTo k L` from cell `a + i` inside a blank-free `Seg` (stored rightwards from `a`)
with a blank at `a - 1`: the head ends on `a - 1`. -/
theorem exec_scanTo_left_seg {k : Fin 3} {τ : Tapes} {a : ℤ} {l : List Symbol} {i : ℕ}
    (hs : Seg (τ.tapes k) a l) (hl : ∀ x ∈ l, x ≠ Symbol.blank)
    (hb : τ.tapes k (a - 1) = .blank) (hh : τ.heads k = a + i) (hi : i < l.length) :
    MExec (scanTo k L) τ (τ.set k (a - 1) (τ.tapes k)) (2 * (i + 1) + 1) := by
  refine (exec_scanTo_left' (j := i + 1) hh rfl (fun n hn => ?_) ?_).congr ?_ rfl
  · have := hs.ne_blank hl (i := i - n) (by omega)
    rwa [show a + ((i - n : ℕ) : ℤ) = a + i - n by omega] at this
  · rw [← hb]; congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- `scanTo k Rt` from cell `a - i` inside a blank-free `SegL` (stored leftwards from `a`)
with a blank at `a + 1`: the head ends on `a + 1`. -/
theorem exec_scanTo_right_segL {k : Fin 3} {τ : Tapes} {a : ℤ} {l : List Symbol} {i : ℕ}
    (hs : SegL (τ.tapes k) a l) (hl : ∀ x ∈ l, x ≠ Symbol.blank)
    (hb : τ.tapes k (a + 1) = .blank) (hh : τ.heads k = a - i) (hi : i < l.length) :
    MExec (scanTo k Rt) τ (τ.set k (a + 1) (τ.tapes k)) (2 * (i + 1) + 1) := by
  refine (exec_scanTo_right' (j := i + 1) hh rfl (fun n hn => ?_) ?_).congr ?_ rfl
  · have := hs.ne_blank hl (i := i - n) (by omega)
    rwa [show a - ((i - n : ℕ) : ℤ) = a - i + n by omega] at this
  · rw [← hb]; congr 1; push_cast; ring
  · congr 1; push_cast; ring

end Mc

/-! ## 4. Encoding facts -/

/-! ### `canon` -/

/-- The defining equation of `canon`, as a rewrite lemma. -/
theorem canon_eq (z : ℤ) : canon z =
    if z = 0 then [.zero] else if z = -1 then [.one]
    else (if z % 2 = 0 then Symbol.zero else .one) :: canon (z / 2) := by
  conv_lhs => rw [canon]

@[simp] theorem canon_zero : canon 0 = [.zero] := by rw [canon_eq]; simp
@[simp] theorem canon_neg_one : canon (-1) = [.one] := by rw [canon_eq]; simp

theorem canon_of_ne {z : ℤ} (h0 : z ≠ 0) (h1 : z ≠ -1) :
    canon z = (if z % 2 = 0 then Symbol.zero else .one) :: canon (z / 2) := by
  rw [canon_eq]; simp [h0, h1]

@[simp] theorem canon_one : canon 1 = [.one, .zero] := by
  rw [canon_of_ne (by decide) (by decide)]; simp

/-- Induction along the recursion of `canon`. -/
theorem canon_induction {motive : ℤ → Prop} (h0 : motive 0) (h1 : motive (-1))
    (hs : ∀ z, z ≠ 0 → z ≠ -1 → motive (z / 2) → motive z) : ∀ z, motive z := by
  intro z
  induction' hn : z.natAbs using Nat.strong_induction_on with n ih generalizing z
  by_cases hz0 : z = 0
  · subst hz0; exact h0
  by_cases hz1 : z = -1
  · subst hz1; exact h1
  exact hs z hz0 hz1 (ih (z / 2).natAbs (by omega) (z / 2) rfl)

theorem canon_ne_nil (z : ℤ) : canon z ≠ [] := by
  rw [canon_eq]; split_ifs <;> simp

theorem canon_length_pos (z : ℤ) : 0 < (canon z).length :=
  List.length_pos_iff.2 (canon_ne_nil z)

theorem canon_no_blank (z : ℤ) : ∀ x ∈ canon z, x ≠ Symbol.blank := by
  induction z using canon_induction with
  | h0 => simp
  | h1 => simp
  | hs z h0 h1 ih =>
    rw [canon_of_ne h0 h1]
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · split_ifs <;> simp
    · exact ih x hx

theorem canon_length_eq_one {z : ℤ} : (canon z).length = 1 ↔ z = 0 ∨ z = -1 := by
  constructor
  · intro h
    by_contra hne
    have hne : z ≠ 0 ∧ z ≠ -1 := by omega
    have h2 : (canon z).length = (canon (z / 2)).length + 1 := by
      rw [canon_of_ne hne.1 hne.2]; simp
    have := canon_length_pos (z / 2)
    omega
  · rintro (rfl | rfl) <;> simp

theorem canon_two_le_length {z : ℤ} (h0 : z ≠ 0) (h1 : z ≠ -1) : 2 ≤ (canon z).length := by
  have := canon_length_pos z
  have h : ¬ (canon z).length = 1 := fun h => by
    rcases canon_length_eq_one.1 h with h | h <;> contradiction
  omega

/-- The lowest digit. -/
theorem canon_head (z : ℤ) :
    (canon z)[0]'(canon_length_pos z) = if z % 2 = 0 then Symbol.zero else .one := by
  by_cases h0 : z = 0
  · subst h0; simp
  by_cases h1 : z = -1
  · subst h1; simp
  simp [canon_of_ne h0 h1]

/-- Halving drops the lowest digit ... -/
theorem canon_half_of_two_le {z : ℤ} (h : 2 ≤ (canon z).length) :
    canon (z / 2) = (canon z).tail := by
  have hne : ¬ (z = 0 ∨ z = -1) := fun h' => by
    have := canon_length_eq_one.2 h'; omega
  have hne : z ≠ 0 ∧ z ≠ -1 := by omega
  rw [canon_of_ne hne.1 hne.2]; rfl

/-- ... except for the one-digit values `0` and `-1`, which are fixed. -/
theorem canon_half_of_length_one {z : ℤ} (h : (canon z).length = 1) : canon (z / 2) = canon z := by
  rcases canon_length_eq_one.1 h with rfl | rfl <;> simp

theorem list_eq_cons_tail {α : Type} (l : List α) (h : 0 < l.length) : l = l[0] :: l.tail := by
  cases l with
  | nil => simp at h
  | cons x l => simp

theorem canon_eq_cons_half {z : ℤ} (h : 2 ≤ (canon z).length) :
    canon z = (canon z)[0]'(by omega) :: canon (z / 2) := by
  rw [canon_half_of_two_le h]
  exact list_eq_cons_tail _ _

/-- The sign symbol (last digit) is `zero` exactly for nonnegative values. -/
theorem canon_getLast (z : ℤ) :
    (canon z).getLast (canon_ne_nil z) = if 0 ≤ z then Symbol.zero else .one := by
  induction z using canon_induction with
  | h0 => simp
  | h1 => simp
  | hs z h0 h1 ih =>
    have hl : (canon z).getLast (canon_ne_nil z) =
        (canon (z / 2)).getLast (canon_ne_nil (z / 2)) := by
      simp only [canon_of_ne h0 h1]
      exact List.getLast_cons (canon_ne_nil (z / 2))
    rw [hl, ih]
    have : (0 ≤ z / 2) ↔ 0 ≤ z := by omega
    simp only [this]

theorem canon_getLast_eq_zero {z : ℤ} :
    (canon z).getLast (canon_ne_nil z) = .zero ↔ 0 ≤ z := by
  rw [canon_getLast]; split_ifs with h <;> simp [h]

theorem canon_getLast_eq_one {z : ℤ} :
    (canon z).getLast (canon_ne_nil z) = .one ↔ z < 0 := by
  rw [canon_getLast]; split_ifs with h <;> simp [h]; omega

/-- Indexed form of the sign symbol. -/
theorem canon_sign (z : ℤ) :
    (canon z)[(canon z).length - 1]'(by have := canon_length_pos z; omega) =
      if 0 ≤ z then Symbol.zero else .one := by
  rw [← canon_getLast z, List.getLast_eq_getElem]

theorem canon_injective : Function.Injective canon := by
  intro a
  induction a using canon_induction with
  | h0 =>
    intro b h
    by_contra hb
    by_cases hb1 : b = -1
    · subst hb1; simp at h
    · have := canon_two_le_length (Ne.symm hb) hb1
      rw [← h] at this; simp at this
  | h1 =>
    intro b h
    by_contra hb
    by_cases hb0 : b = 0
    · subst hb0; simp at h
    · have := canon_two_le_length hb0 (Ne.symm hb)
      rw [← h] at this; simp at this
  | hs a h0 h1 ih =>
    intro b h
    have ha := canon_two_le_length h0 h1
    have hb0 : b ≠ 0 := by rintro rfl; rw [h] at ha; simp at ha
    have hb1 : b ≠ -1 := by rintro rfl; rw [h] at ha; simp at ha
    rw [canon_of_ne h0 h1, canon_of_ne hb0 hb1] at h
    obtain ⟨hh, ht⟩ := List.cons.inj h
    have h2 := ih ht
    have hpar : (a % 2 = 0 ↔ b % 2 = 0) := by
      by_cases ha2 : a % 2 = 0 <;> by_cases hb2 : b % 2 = 0 <;> simp_all
    omega

theorem canon_inj {a b : ℤ} : canon a = canon b ↔ a = b := canon_injective.eq_iff

theorem canon_eq_zero_iff {z : ℤ} : canon z = [.zero] ↔ z = 0 := by
  rw [← canon_zero, canon_inj]

/-- Zero test as the microcode performs it: lowest digit `zero` and no further digit. -/
theorem canon_zero_test {z : ℤ} :
    ((canon z)[0]'(canon_length_pos z) = .zero ∧ (canon z).length = 1) ↔ z = 0 := by
  constructor
  · rintro ⟨h0, h1⟩
    rcases canon_length_eq_one.1 h1 with rfl | rfl
    · rfl
    · simp at h0
  · rintro rfl; simp

/-- Complementing all digits: `canon (-1 - z)` has the same length as `canon z`. -/
theorem canon_length_compl (z : ℤ) : (canon (-1 - z)).length = (canon z).length := by
  induction z using canon_induction with
  | h0 => simp
  | h1 => simp
  | hs z h0 h1 ih =>
    rw [canon_of_ne h0 h1, canon_of_ne (by omega) (by omega)]
    have : (-1 - z) / 2 = -1 - z / 2 := by omega
    simp [this, ih]

theorem canon_length_of_nonneg {z : ℤ} (hz : 0 ≤ z) : (canon z).length = Nat.size z.toNat + 1 := by
  induction z using canon_induction with
  | h0 => simp
  | h1 => omega
  | hs z h0 h1 ih =>
    rw [canon_of_ne h0 h1, List.length_cons, ih (by omega)]
    have h2 : (z / 2).toNat = z.toNat / 2 := by omega
    have hpos : 0 < z.toNat := by omega
    rw [h2]
    congr 1
    apply le_antisymm
    · rw [Nat.succ_le_iff, Nat.lt_size]
      by_cases hsz : (z.toNat / 2).size = 0
      · rw [hsz]; simp; omega
      · have : 2 ^ ((z.toNat / 2).size - 1) ≤ z.toNat / 2 := by
          rw [← Nat.lt_size]; omega
        calc 2 ^ (z.toNat / 2).size = 2 * 2 ^ ((z.toNat / 2).size - 1) := by
              rw [← pow_succ']; congr 1; omega
          _ ≤ z.toNat := by omega
    · rw [Nat.size_le]
      have := Nat.lt_size_self (z.toNat / 2)
      have h3 : z.toNat < 2 * 2 ^ (z.toNat / 2).size := by omega
      calc z.toNat < 2 * 2 ^ (z.toNat / 2).size := h3
        _ = 2 ^ ((z.toNat / 2).size + 1) := by rw [pow_succ]; ring

theorem canon_length_le (z : ℤ) : (canon z).length ≤ Nat.size z.natAbs + 2 := by
  by_cases hz : 0 ≤ z
  · rw [canon_length_of_nonneg hz]
    have : z.toNat = z.natAbs := by omega
    rw [this]; omega
  · rw [← canon_length_compl z, canon_length_of_nonneg (by omega)]
    have : (-1 - z).toNat ≤ z.natAbs := by omega
    have := Nat.size_le_size this
    omega

/-! ### `regionBits` -/

theorem regionBits_eq (r : ℕ) : regionBits r =
    [pairHi (codeSym (r % 3)), pairLo (codeSym (r % 3)),
     pairHi (codeSym (r / 3 % 3)), pairLo (codeSym (r / 3 % 3)),
     pairHi (codeSym (r / 9 % 3)), pairLo (codeSym (r / 9 % 3)),
     pairHi (codeSym (r / 27 % 3)), pairLo (codeSym (r / 27 % 3))] := by
  simp [regionBits, List.range_succ]

@[simp] theorem regionBits_length (r : ℕ) : (regionBits r).length = 8 := by
  simp [regionBits_eq]

theorem pairHi_ne_blank (x : Symbol) : pairHi x ≠ .blank := by cases x <;> simp [pairHi]
theorem pairLo_ne_blank (x : Symbol) : pairLo x ≠ .blank := by cases x <;> simp [pairLo]

theorem regionBits_no_blank (r : ℕ) : ∀ x ∈ regionBits r, x ≠ Symbol.blank := by
  intro x hx
  simp only [regionBits_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact pairHi_ne_blank _ | exact pairLo_ne_blank _

theorem regionBits_zero : regionBits 0 = List.replicate 8 .zero := by
  simp [regionBits_eq, codeSym, pairHi, pairLo, List.replicate]

theorem pair_inj {a b : ℕ} (ha : a < 3) (hb : b < 3)
    (h1 : pairHi (codeSym a) = pairHi (codeSym b)) (h2 : pairLo (codeSym a) = pairLo (codeSym b)) :
    a = b := by
  interval_cases a <;> interval_cases b <;> simp_all [codeSym, pairHi, pairLo]

theorem regionBits_inj {a b : ℕ} (ha : a < 81) (hb : b < 81) (h : regionBits a = regionBits b) :
    a = b := by
  simp only [regionBits_eq, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have e0 := pair_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h1 h2
  have e1 := pair_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h3 h4
  have e2 := pair_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h5 h6
  have e3 := pair_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h7 h8
  omega

/-! ### `encodeEntry` and `logCells` -/

/-- No two adjacent blanks. -/
def NoBB (l : List Symbol) : Prop :=
  ∀ i (h : i + 1 < l.length), ¬ (l[i] = Symbol.blank ∧ l[i + 1] = Symbol.blank)

theorem noBB_of_no_blank {l : List Symbol} (h : ∀ x ∈ l, x ≠ Symbol.blank) : NoBB l :=
  fun i hi hb => h _ (List.getElem_mem (by omega)) hb.1

/-- Appending a list whose first symbol is nonblank. -/
theorem NoBB.append {l₁ l₂ : List Symbol} (h₁ : NoBB l₁) (h₂ : NoBB l₂)
    (hh : ∀ h : 0 < l₂.length, l₂[0] ≠ Symbol.blank) : NoBB (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases c1 : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left c1]
    exact h₁ i c1
  by_cases c2 : i + 1 = l₁.length
  · rw [List.getElem_append_right (i := i + 1) (by omega)]
    intro hb
    refine hh (by omega) ?_
    have := hb.2
    simpa [c2] using this
  · rw [List.getElem_append_right (i := i) (by omega),
      List.getElem_append_right (i := i + 1) (by omega)]
    have := h₂ (i - l₁.length) (by omega)
    have e : i - l₁.length + 1 = i + 1 - l₁.length := by omega
    simpa only [e] using this

/-- A blank-free list followed by one blank. -/
theorem noBB_append_blank {l : List Symbol} (h : ∀ x ∈ l, x ≠ Symbol.blank) :
    NoBB (l ++ [Symbol.blank]) := by
  intro i hi hb
  simp at hi
  have := hb.1
  rw [List.getElem_append_left (by omega)] at this
  exact h _ (List.getElem_mem _) this

theorem encodeEntry_eq (e : Entry) : encodeEntry e =
    (canon e.val ++ [.blank]) ++ ((regionBits e.reg ++ canon e.idx) ++ [.blank]) := by
  simp [encodeEntry]

@[simp] theorem encodeEntry_length (e : Entry) :
    (encodeEntry e).length = (canon e.val).length + (canon e.idx).length + 10 := by
  simp [encodeEntry]; omega

theorem encodeEntry_ne_nil (e : Entry) : encodeEntry e ≠ [] := by
  intro h; have := encodeEntry_length e; rw [h] at this; simp at this

/-- The first symbol of an entry is the lowest value digit, hence nonblank. -/
theorem encodeEntry_head_ne_blank (e : Entry) (h : 0 < (encodeEntry e).length) :
    (encodeEntry e)[0] ≠ Symbol.blank := by
  have hp := canon_length_pos e.val
  have : (encodeEntry e)[0] = (canon e.val)[0] := by
    simp only [encodeEntry, List.append_assoc]
    rw [List.getElem_append_left hp]
  rw [this]
  exact canon_no_blank _ _ (List.getElem_mem _)

/-- An entry ends with a blank. -/
theorem encodeEntry_getLast (e : Entry) :
    (encodeEntry e).getLast (encodeEntry_ne_nil e) = .blank := by
  simp [encodeEntry]

theorem key_no_blank (e : Entry) : ∀ x ∈ regionBits e.reg ++ canon e.idx, x ≠ Symbol.blank := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact regionBits_no_blank _ x h
  · exact canon_no_blank _ x h

theorem encodeEntry_noBB (e : Entry) : NoBB (encodeEntry e) := by
  rw [encodeEntry_eq]
  refine (noBB_append_blank (canon_no_blank _)).append (noBB_append_blank (key_no_blank e)) ?_
  intro h
  have e1 : (regionBits e.reg ++ canon e.idx ++ [Symbol.blank])[0]'h =
      (regionBits e.reg)[0]'(by simp) := by
    simp only [List.append_assoc]
    rw [List.getElem_append_left (by simp)]
  rw [e1]
  exact regionBits_no_blank _ _ (List.getElem_mem _)

theorem logCells_nil : logCells [] = encodeEntry dummyEntry := by simp [logCells]

theorem logCells_cons (e : Entry) (log : List Entry) :
    logCells (e :: log) = logCells log ++ encodeEntry e := by
  simp [logCells, List.flatMap_append]

theorem logCells_length_nil : (logCells []).length = 12 := by
  simp [logCells_nil, dummyEntry]

theorem logCells_length_cons (e : Entry) (log : List Entry) :
    (logCells (e :: log)).length =
      (logCells log).length + ((canon e.val).length + (canon e.idx).length + 10) := by
  simp [logCells_cons]

theorem logCells_length_pos (log : List Entry) : 12 ≤ (logCells log).length := by
  induction log with
  | nil => simp [logCells_length_nil]
  | cons e log ih => rw [logCells_length_cons]; omega

theorem logCells_ne_nil (log : List Entry) : logCells log ≠ [] := by
  intro h; have := logCells_length_pos log; rw [h] at this; simp at this

theorem logCells_noBB (log : List Entry) : NoBB (logCells log) := by
  induction log with
  | nil => rw [logCells_nil]; exact encodeEntry_noBB _
  | cons e log ih =>
    rw [logCells_cons]
    exact ih.append (encodeEntry_noBB e) (encodeEntry_head_ne_blank e)

/-- The log ends with a blank (the terminator of the newest key). -/
theorem logCells_getLast (log : List Entry) :
    (logCells log).getLast (logCells_ne_nil log) = .blank := by
  cases log with
  | nil => simp [logCells_nil, encodeEntry_getLast]
  | cons e log =>
    simp [logCells_cons, encodeEntry]

/-- The first log symbol is nonblank. -/
theorem logCells_head_ne_blank (log : List Entry) :
    (logCells log)[0]'(by have := logCells_length_pos log; omega) ≠ Symbol.blank := by
  have h : (logCells log)[0]'(by have := logCells_length_pos log; omega) =
      (encodeEntry dummyEntry)[0]'(by simp) := by
    simp only [logCells]
    rw [List.getElem_append_left (by simp)]
  rw [h]; exact encodeEntry_head_ne_blank _ _

/-! ### `encodeInstr`, `encodeText`, `textCells` -/

@[simp] theorem encodeInstr_length (i : Instr) : (encodeInstr i).length = 7 := rfl

theorem codeSym_eq_blank {n : ℕ} : codeSym n = .blank ↔ n = 0 := by
  rcases n with _ | _ | n <;> simp [codeSym]

theorem codeSym_inj {a b : ℕ} (ha : a < 3) (hb : b < 3) (h : codeSym a = codeSym b) : a = b := by
  interval_cases a <;> interval_cases b <;> simp_all [codeSym]

/-- The first symbol of an instruction is never blank. -/
theorem encodeInstr_head_ne_blank (i : Instr) : (encodeInstr i)[0] ≠ Symbol.blank := by
  simp only [encodeInstr, List.getElem_cons_zero]; split_ifs <;> simp

/-- The three opcode symbols. -/
theorem encodeInstr_opcode (i : Instr) :
    (encodeInstr i)[0] = (if i.op.index < 9 then Symbol.zero else .one) ∧
    (encodeInstr i)[1] = codeSym (i.op.index % 9 / 3) ∧
    (encodeInstr i)[2] = codeSym (i.op.index % 3) := ⟨rfl, rfl, rfl⟩

/-- The four argument symbols (most significant ternary digit first). -/
theorem encodeInstr_arg (i : Instr) :
    (encodeInstr i)[3] = codeSym (i.arg / 27 % 3) ∧ (encodeInstr i)[4] = codeSym (i.arg / 9 % 3) ∧
    (encodeInstr i)[5] = codeSym (i.arg / 3 % 3) ∧ (encodeInstr i)[6] = codeSym (i.arg % 3) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Opcode symbols of every operation, for decoding. -/
theorem encodeInstr_take3 (op : Op) (a : ℕ) : (encodeInstr ⟨op, a⟩).take 3 =
    match op with
    | .load => [.zero, .blank, .blank] | .store => [.zero, .blank, .zero]
    | .add => [.zero, .blank, .one] | .sub => [.zero, .zero, .blank]
    | .get => [.zero, .zero, .zero] | .put => [.zero, .zero, .one]
    | .half => [.zero, .one, .blank] | .one => [.zero, .one, .zero]
    | .jz => [.zero, .one, .one] | .jneg => [.one, .blank, .blank]
    | .jmpf => [.one, .blank, .zero] | .jmpb => [.one, .blank, .one]
    | .label => [.one, .zero, .blank] | .insym => [.one, .zero, .zero]
    | .outsym => [.one, .zero, .one] | .halt => [.one, .one, .blank]
    | .call => [.one, .one, .zero] | .ret => [.one, .one, .one] := by
  cases op <;> simp [encodeInstr, Op.index, codeSym]

theorem Op.index_lt (op : Op) : op.index < 18 := by cases op <;> simp [Op.index]

theorem Op.index_injective : Function.Injective Op.index := by
  intro a b h; cases a <;> cases b <;> simp_all [Op.index]

@[simp] theorem encodeText_nil : encodeText [] = [] := rfl

@[simp] theorem encodeText_cons (i : Instr) (prog : List Instr) :
    encodeText (i :: prog) = encodeInstr i ++ encodeText prog := by
  simp [encodeText]

@[simp] theorem encodeText_length (prog : List Instr) :
    (encodeText prog).length = 7 * prog.length := by
  induction prog with
  | nil => simp
  | cons i prog ih => simp [ih]; omega

theorem encodeText_getElem? (prog : List Instr) (i j : ℕ) (hj : j < 7) :
    (encodeText prog)[7 * i + j]? = prog[i]?.bind fun x => (encodeInstr x)[j]? := by
  induction prog generalizing i with
  | nil => simp
  | cons a prog ih =>
    cases i with
    | zero =>
      simp only [encodeText_cons, Nat.mul_zero, Nat.zero_add]
      rw [List.getElem?_append_left (by simpa using hj)]
      simp
    | succ i =>
      simp only [encodeText_cons]
      rw [List.getElem?_append_right (by simp; omega)]
      rw [show 7 * (i + 1) + j - (encodeInstr a).length = 7 * i + j by simp; omega, ih]
      simp

/-- Symbol `j` of instruction `i` of the text. -/
theorem encodeText_getElem (prog : List Instr) {i j : ℕ} (hi : i < prog.length) (hj : j < 7) :
    (encodeText prog)[7 * i + j]'(by simp; omega) = (encodeInstr prog[i])[j]'(by simpa using hj) := by
  have h := encodeText_getElem? prog i j hj
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hi] at h
  simp only [Option.bind_some] at h
  rw [List.getElem?_eq_getElem (by simpa using hj)] at h
  exact Option.some.inj h

@[simp] theorem textCells_none (prog : List Instr) : textCells prog none = encodeText prog := rfl

@[simp] theorem textCells_length (prog : List Instr) (r : Option ℕ) :
    (textCells prog r).length = 7 * prog.length := by
  cases r <;> simp [textCells]

/-- Away from the first symbol of an instruction the call mark is invisible. -/
theorem textCells_getElem (prog : List Instr) (r : Option ℕ) {i j : ℕ} (hi : i < prog.length)
    (hj0 : 0 < j) (hj : j < 7) :
    (textCells prog r)[7 * i + j]'(by simp; omega) = (encodeInstr prog[i])[j]'(by simpa using hj) := by
  rw [← encodeText_getElem prog hi hj]
  cases r with
  | none => rfl
  | some q =>
    simp only [textCells]
    rw [List.getElem_set_ne (by omega)]

/-- The first symbol of instruction `i`, unless `i` is the marked call. -/
theorem textCells_getElem_zero (prog : List Instr) (r : Option ℕ) {i : ℕ} (hi : i < prog.length)
    (hr : ∀ q, r = some q → q - 1 ≠ i) :
    (textCells prog r)[7 * i]'(by simp; omega) = (encodeInstr prog[i])[0] := by
  have h := encodeText_getElem prog hi (j := 0) (by omega)
  simp only [Nat.add_zero] at h
  refine Eq.trans ?_ h
  cases r with
  | none => rfl
  | some q =>
    simp only [textCells]
    rw [List.getElem_set_ne (by have := hr q rfl; omega)]

/-- The first symbol of the marked call is blank. -/
theorem textCells_getElem_mark (prog : List Instr) {q : ℕ} (hq : q - 1 < prog.length) :
    (textCells prog (some q))[7 * (q - 1)]'(by simp; omega) = .blank := by
  simp [textCells]

/-! ## 5. `RepAt` plumbing

`RepAt` splits into one predicate per tape; an opcode that touches one tape only
has to re-establish that tape's predicate (`repAt_iff`, and the `congr` lemmas). -/

theorem boolSym_ne_blank (b : Bool) : boolSym b ≠ .blank := by cases b <;> simp [boolSym]

theorem tapeOf_neg (l : List Symbol) {p : ℤ} (hp : p < 0) : tapeOf l p = .blank := by
  simp [tapeOf, hp]

theorem tapeOf_nat (l : List Symbol) (i : ℕ) : tapeOf l i = l[i]?.getD .blank := by
  simp [tapeOf]

/-- Tape 0 part of `RepAt`: the text and the head. -/
structure Rep0 (prog : List Instr) (ret : Option ℕ) (pc : ℕ) (τ : Tapes) (P off : ℤ) : Prop where
  text : Seg (τ.tapes 0) P (textCells prog ret)
  head0 : τ.heads 0 = P + 7 * pc + off

/-- Output part of a tape-1 content `f` (cells `≥ -1`). -/
structure OutLay (f : ℤ → Symbol) (out : List Bool) : Prop where
  seg : Seg f 0 (out.map boolSym)
  outEnd : ∀ p : ℤ, (out.length : ℤ) ≤ p → f p = .blank
  gap : f (-1) = .blank

/-- Accumulator part of a tape-1 content `f` (cells `≤ -2`): the blank-free digit
list `l` leftwards from cell -2, blanks beyond. -/
structure AccLay (f : ℤ → Symbol) (l : List Symbol) : Prop where
  acc : SegL f (-2) l
  accEnd : ∀ p : ℤ, p < -1 - (l.length : ℤ) → f p = .blank
  nb : ∀ x ∈ l, x ≠ Symbol.blank

/-- Tape 1 part of `RepAt`. -/
structure Rep1 (acc : ℤ) (out : List Bool) (τ : Tapes) : Prop where
  head1 : τ.heads 1 = -2
  accL : AccLay (τ.tapes 1) (canon acc)
  outL : OutLay (τ.tapes 1) out

/-- Tape 2 part of `RepAt`. -/
structure Rep2 (log : List Entry) (inp : List Bool) (c : ℕ) (τ : Tapes) : Prop where
  zero2 : τ.tapes 2 0 = .blank
  neg2 : τ.tapes 2 (-1) = .blank
  consumed : ∀ p : ℤ, -1 - (c : ℤ) ≤ p → p ≤ -2 → τ.tapes 2 p = .blank
  inpSeg : SegL (τ.tapes 2) (-2 - (c : ℤ)) (inp.map boolSym)
  inpEnd : ∀ p : ℤ, p < -1 - (c : ℤ) - (inp.length : ℤ) → τ.tapes 2 p = .blank
  logSeg : Seg (τ.tapes 2) 1 (logCells log)
  logEnd : ∀ p : ℤ, 1 + ((logCells log).length : ℤ) ≤ p → τ.tapes 2 p = .blank
  head2 : τ.heads 2 = 1 + ((logCells log).length : ℤ)

theorem repAt_iff {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {off : ℤ} :
    RepAt prog s τ P c off ↔
      Rep0 prog s.ret s.pc τ P off ∧ Rep1 s.acc s.out τ ∧ Rep2 s.log s.inp c τ := by
  constructor
  · intro h
    exact ⟨⟨h.text, h.head0⟩, ⟨h.head1, ⟨h.acc, h.accEnd, canon_no_blank _⟩, ⟨h.out, h.outEnd, h.gap⟩⟩,
      ⟨h.zero2, h.neg2, h.consumed, h.inp, h.inpEnd, h.log, h.logEnd, h.head2⟩⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0.text, h0.head0, h1.outL.seg, h1.outL.outEnd, h1.outL.gap, h1.accL.acc, h1.accL.accEnd,
      h1.head1, h2.zero2, h2.neg2, h2.consumed, h2.inpSeg, h2.inpEnd, h2.logSeg, h2.logEnd, h2.head2⟩

theorem RepAt.rep0 {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {off : ℤ}
    (h : RepAt prog s τ P c off) : Rep0 prog s.ret s.pc τ P off := (repAt_iff.1 h).1
theorem RepAt.rep1 {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {off : ℤ}
    (h : RepAt prog s τ P c off) : Rep1 s.acc s.out τ := (repAt_iff.1 h).2.1
theorem RepAt.rep2 {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {off : ℤ}
    (h : RepAt prog s τ P c off) : Rep2 s.log s.inp c τ := (repAt_iff.1 h).2.2

/-- Assemble `RepAt` from the three per-tape predicates. -/
theorem RepAt.of_parts {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {off : ℤ}
    (h0 : Rep0 prog s.ret s.pc τ P off) (h1 : Rep1 s.acc s.out τ) (h2 : Rep2 s.log s.inp c τ) :
    RepAt prog s τ P c off := repAt_iff.2 ⟨h0, h1, h2⟩

/-! ### Tape 0 -/

theorem Rep0.congr {prog : List Instr} {ret : Option ℕ} {pc : ℕ} {τ τ' : Tapes} {P off : ℤ}
    (h : Rep0 prog ret pc τ P off) (hh : τ'.heads 0 = τ.heads 0) (ht : τ'.tapes 0 = τ.tapes 0) :
    Rep0 prog ret pc τ' P off := ⟨by rw [ht]; exact h.text, by rw [hh]; exact h.head0⟩

/-- Change the displacement (and possibly the instruction counter). -/
theorem Rep0.reoff {prog : List Instr} {ret : Option ℕ} {pc pc' : ℕ} {τ τ' : Tapes}
    {P off off' : ℤ} (h : Rep0 prog ret pc τ P off) (ht : τ'.tapes 0 = τ.tapes 0)
    (hh : τ'.heads 0 = τ.heads 0 + (7 * (pc' : ℤ) + off' - (7 * pc + off))) :
    Rep0 prog ret pc' τ' P off' := ⟨by rw [ht]; exact h.text, by rw [hh, h.head0]; ring⟩

theorem Rep0.moveBy {prog : List Instr} {ret : Option ℕ} {pc : ℕ} {τ : Tapes} {P off : ℤ}
    (h : Rep0 prog ret pc τ P off) (d : ℤ) : Rep0 prog ret pc (τ.moveBy 0 d) P (off + d) :=
  h.reoff rfl (by simp)

/-- Displacement 7 is the start of the next instruction. -/
theorem Rep0.next {prog : List Instr} {ret : Option ℕ} {pc : ℕ} {τ : Tapes} {P : ℤ}
    (h : Rep0 prog ret pc τ P 7) : Rep0 prog ret (pc + 1) τ P 0 :=
  h.reoff rfl (by push_cast; ring)

/-- After the opcode: skipping the four argument symbols reaches the next instruction. -/
theorem Rep0.skip4 {prog : List Instr} {ret : Option ℕ} {pc : ℕ} {τ : Tapes} {P : ℤ}
    (h : Rep0 prog ret pc τ P 3) : Rep0 prog ret (pc + 1) (τ.moveBy 0 4) P 0 :=
  h.reoff rfl (by simp; ring)

/-- The symbol scanned on tape 0 at displacement `j ∈ 1..6` of instruction `pc`. -/
theorem Rep0.scan {prog : List Instr} {ret : Option ℕ} {pc : ℕ} {τ : Tapes} {P : ℤ} {j : ℕ}
    (h : Rep0 prog ret pc τ P j) (hpc : pc < prog.length) (hj0 : 0 < j) (hj : j < 7) :
    τ.tapes 0 (τ.heads 0) = (encodeInstr prog[pc])[j]'(by simpa using hj) := by
  have := h.text (7 * pc + j) (by simp; omega)
  rw [textCells_getElem prog ret hpc hj0 hj] at this
  rw [h.head0, ← this]; congr 1; push_cast; ring

/-- The symbol scanned on tape 0 at the start of instruction `pc` (not the marked call). -/
theorem Rep0.scan_zero {prog : List Instr} {ret : Option ℕ} {pc : ℕ} {τ : Tapes} {P : ℤ}
    (h : Rep0 prog ret pc τ P 0) (hpc : pc < prog.length) (hr : ∀ q, ret = some q → q - 1 ≠ pc) :
    τ.tapes 0 (τ.heads 0) = (encodeInstr prog[pc])[0] := by
  have := h.text (7 * pc) (by simp; omega)
  rw [textCells_getElem_zero prog ret hpc hr] at this
  rw [h.head0, ← this]; congr 1; push_cast; ring

/-! ### Tape 1 -/

theorem AccLay.cell {f : ℤ → Symbol} {l : List Symbol} (h : AccLay f l) {i : ℕ}
    (hi : i < l.length) : f (-2 - i) = l[i] := h.acc i hi

theorem AccLay.cell_ne_blank {f : ℤ → Symbol} {l : List Symbol} (h : AccLay f l) {i : ℕ}
    (hi : i < l.length) : f (-2 - i) ≠ .blank := h.acc.ne_blank h.nb hi

/-- The cell just left of the accumulator is blank. -/
theorem AccLay.left_blank {f : ℤ → Symbol} {l : List Symbol} (h : AccLay f l) :
    f (-2 - l.length) = .blank := h.accEnd _ (by omega)

theorem AccLay.congr {f g : ℤ → Symbol} {l : List Symbol} (h : AccLay f l)
    (hfg : ∀ p, p ≤ -2 → g p = f p) : AccLay g l :=
  ⟨h.acc.congr fun p hp _ => hfg p hp, fun p hp => by rw [hfg p (by omega)]; exact h.accEnd p hp,
    h.nb⟩

/-- Build an accumulator layout from a description of every cell `≤ -2`. -/
theorem AccLay.of_cells {f : ℤ → Symbol} {l : List Symbol} (hnb : ∀ x ∈ l, x ≠ Symbol.blank)
    (hc : ∀ p : ℤ, p ≤ -2 → f p = l[(-2 - p).toNat]?.getD .blank) : AccLay f l := by
  refine ⟨fun i hi => ?_, fun p hp => ?_, hnb⟩
  · rw [hc _ (by omega), show (-2 - (-2 - (i : ℤ))).toNat = i by omega]; simp [hi]
  · rw [hc _ (by omega), List.getElem?_eq_none (by omega)]; rfl

theorem AccLay.cells {f : ℤ → Symbol} {l : List Symbol} (h : AccLay f l) {p : ℤ} (hp : p ≤ -2) :
    f p = l[(-2 - p).toNat]?.getD .blank := by
  by_cases hlt : (-2 - p).toNat < l.length
  · rw [List.getElem?_eq_getElem hlt, ← h.acc _ hlt]
    simp only [Option.getD_some]; congr 1; omega
  · rw [List.getElem?_eq_none (by omega), h.accEnd p (by omega)]; rfl

theorem OutLay.cell {f : ℤ → Symbol} {out : List Bool} (h : OutLay f out) {i : ℕ}
    (hi : i < out.length) : f i = boolSym out[i] := by
  have := h.seg i (by simpa using hi)
  simpa using this

theorem OutLay.cell_ne_blank {f : ℤ → Symbol} {out : List Bool} (h : OutLay f out) {i : ℕ}
    (hi : i < out.length) : f i ≠ .blank := by
  rw [h.cell hi]; exact boolSym_ne_blank _

theorem OutLay.end_blank {f : ℤ → Symbol} {out : List Bool} (h : OutLay f out) :
    f out.length = .blank := h.outEnd _ le_rfl

theorem OutLay.congr {f g : ℤ → Symbol} {out : List Bool} (h : OutLay f out)
    (hfg : ∀ p, -1 ≤ p → g p = f p) : OutLay g out :=
  ⟨h.seg.congr fun p hp _ => hfg p (by omega),
    fun p hp => by rw [hfg p (by omega)]; exact h.outEnd p hp, by rw [hfg _ le_rfl]; exact h.gap⟩

/-- Appending one output symbol. -/
theorem OutLay.snoc {f : ℤ → Symbol} {out : List Bool} (h : OutLay f out) (b : Bool) :
    OutLay (Function.update f out.length (boolSym b)) (out ++ [b]) := by
  refine ⟨?_, fun p hp => ?_, ?_⟩
  · rw [List.map_append, seg_append]
    refine ⟨h.seg.congr fun p hp1 hp2 => Function.update_of_ne ?_ _ _, ?_⟩
    · simp only [List.length_map] at hp2; omega
    · intro i hi
      have : i = 0 := by simpa using hi
      subst this
      simp
  · simp only [List.length_append, List.length_cons, List.length_nil] at hp
    rw [Function.update_of_ne (by push_cast at hp; omega)]
    exact h.outEnd p (by push_cast at hp; omega)
  · rw [Function.update_of_ne (by omega)]; exact h.gap

/-- With the accumulator erased, tape 1 is exactly the output tape. -/
theorem OutLay.eq_tapeOf {f : ℤ → Symbol} {out : List Bool} (h : OutLay f out)
    (hb : ∀ p : ℤ, p ≤ -2 → f p = .blank) : f = tapeOf (out.map boolSym) := by
  funext p
  by_cases hp : p < 0
  · rw [tapeOf_neg _ hp]
    by_cases hp' : p ≤ -2
    · exact hb p hp'
    · rw [show p = -1 by omega]; exact h.gap
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, p = i := ⟨p.toNat, by omega⟩
    rw [tapeOf_nat]
    by_cases hi : i < out.length
    · rw [List.getElem?_eq_getElem (by simpa using hi)]
      simpa using h.cell hi
    · rw [List.getElem?_eq_none (by simp; omega)]
      exact h.outEnd _ (by omega)

theorem Rep1.congr {acc : ℤ} {out : List Bool} {τ τ' : Tapes} (h : Rep1 acc out τ)
    (hh : τ'.heads 1 = τ.heads 1) (ht : τ'.tapes 1 = τ.tapes 1) : Rep1 acc out τ' :=
  ⟨by rw [hh]; exact h.head1, by rw [ht]; exact h.accL, by rw [ht]; exact h.outL⟩

/-- At rest tape 1 scans the lowest accumulator digit. -/
theorem Rep1.scan {acc : ℤ} {out : List Bool} {τ : Tapes} (h : Rep1 acc out τ) :
    τ.tapes 1 (τ.heads 1) = (canon acc)[0]'(canon_length_pos acc) := by
  rw [h.head1]; simpa using h.accL.cell (canon_length_pos acc)

/-! ### Tape 2 -/

theorem Rep2.congr {log : List Entry} {inp : List Bool} {c : ℕ} {τ τ' : Tapes}
    (h : Rep2 log inp c τ) (hh : τ'.heads 2 = τ.heads 2) (ht : τ'.tapes 2 = τ.tapes 2) :
    Rep2 log inp c τ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨by rw [ht]; exact h1, by rw [ht]; exact h2, by rw [ht]; exact h3, by rw [ht]; exact h4,
    by rw [ht]; exact h5, by rw [ht]; exact h6, by rw [ht]; exact h7, by rw [hh]; exact h8⟩

/-- At rest tape 2 scans the blank after the log. -/
theorem Rep2.scan {log : List Entry} {inp : List Bool} {c : ℕ} {τ : Tapes} (h : Rep2 log inp c τ) :
    τ.tapes 2 (τ.heads 2) = .blank := by
  rw [h.head2]; exact h.logEnd _ le_rfl

/-! ### `RepAt` -/

/-- Moving head 0 changes the displacement. -/
theorem RepAt.moveBy0 {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {off : ℤ}
    (h : RepAt prog s τ P c off) (d : ℤ) : RepAt prog s (τ.moveBy 0 d) P c (off + d) :=
  RepAt.of_parts (h.rep0.moveBy d) (h.rep1.congr (by simp) rfl) (h.rep2.congr (by simp) rfl)

/-- Change the displacement, given the head position. -/
theorem RepAt.reoff {prog : List Instr} {s : VState} {τ τ' : Tapes} {P : ℤ} {c : ℕ} {off off' : ℤ}
    (h : RepAt prog s τ P c off) (ht : τ'.tapes = τ.tapes) (h1 : τ'.heads 1 = τ.heads 1)
    (h2 : τ'.heads 2 = τ.heads 2) (h0 : τ'.heads 0 = τ.heads 0 + (off' - off)) :
    RepAt prog s τ' P c off' :=
  RepAt.of_parts (h.rep0.reoff (by rw [ht]) (by rw [h0]; ring)) (h.rep1.congr h1 (by rw [ht]))
    (h.rep2.congr h2 (by rw [ht]))

theorem RepAt.scan1 {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {off : ℤ}
    (h : RepAt prog s τ P c off) :
    τ.tapes 1 (τ.heads 1) = (canon s.acc)[0]'(canon_length_pos s.acc) := h.rep1.scan

theorem RepAt.scan2 {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {off : ℤ}
    (h : RepAt prog s τ P c off) : τ.tapes 2 (τ.heads 2) = .blank := h.rep2.scan

/-- Tape 0 scans the text symbol at `7 * pc + off` (general form). -/
theorem RepAt.scan0 {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {n : ℕ}
    (h : RepAt prog s τ P c n) (hn : 7 * s.pc + n < 7 * prog.length) :
    τ.tapes 0 (τ.heads 0) = (textCells prog s.ret)[7 * s.pc + n]'(by simpa using hn) := by
  have := h.text (7 * s.pc + n) (by simpa using hn)
  rw [h.head0, ← this]; congr 1; push_cast; ring

/-- Tape 0 scans symbol `j ∈ 1..6` of the current instruction. -/
theorem RepAt.scan0_instr {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {j : ℕ}
    (h : RepAt prog s τ P c j) (hpc : s.pc < prog.length) (hj0 : 0 < j) (hj : j < 7) :
    τ.tapes 0 (τ.heads 0) = (encodeInstr prog[s.pc])[j]'(by simpa using hj) :=
  h.rep0.scan hpc hj0 hj

/-! ### `extent` -/

theorem extent_eq (prog : List Instr) (s : VState) (c : ℕ) : extent prog s c =
    7 * prog.length + (canon s.acc).length + s.out.length + c + s.inp.length +
      (logCells s.log).length + 16 := rfl

theorem extent_pos (prog : List Instr) (s : VState) (c : ℕ) : 29 ≤ extent prog s c := by
  have := canon_length_pos s.acc
  have := logCells_length_pos s.log
  rw [extent_eq]; omega

theorem acc_le_extent (prog : List Instr) (s : VState) (c : ℕ) :
    (canon s.acc).length + 28 ≤ extent prog s c := by
  have := logCells_length_pos s.log
  rw [extent_eq]; omega

theorem out_le_extent (prog : List Instr) (s : VState) (c : ℕ) :
    s.out.length + 29 ≤ extent prog s c := by
  have := canon_length_pos s.acc
  have := logCells_length_pos s.log
  rw [extent_eq]; omega

theorem log_le_extent (prog : List Instr) (s : VState) (c : ℕ) :
    (logCells s.log).length + 17 ≤ extent prog s c := by
  have := canon_length_pos s.acc
  rw [extent_eq]; omega

theorem text_le_extent (prog : List Instr) (s : VState) (c : ℕ) :
    7 * prog.length + 29 ≤ extent prog s c := by
  have := canon_length_pos s.acc
  have := logCells_length_pos s.log
  rw [extent_eq]; omega

theorem inp_le_extent (prog : List Instr) (s : VState) (c : ℕ) :
    c + s.inp.length + 29 ≤ extent prog s c := by
  have := canon_length_pos s.acc
  have := logCells_length_pos s.log
  rw [extent_eq]; omega

/-- `extent` does not depend on `pc` or `ret`. -/
theorem extent_congr (prog : List Instr) {s s' : VState} (c : ℕ) (ha : s'.acc = s.acc)
    (ho : s'.out = s.out) (hi : s'.inp = s.inp) (hl : s'.log = s.log) :
    extent prog s' c = extent prog s c := by
  simp [extent_eq, ha, ho, hi, hl]

end HermiteSVP.Candidate
