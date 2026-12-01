import Mathlib.Data.Fin.Basic

/-! # The fixed three-tape machine

Every transition reads and writes one cell per tape and moves each head at most
one cell. All tapes are unbounded. The program is one finite transition table.
The lattice input/output encoding and the theorem are in Challenge.lean.
-/

namespace HermiteSVP

/-! ## A fixed, unbounded bit machine -/

inductive Symbol where
  | blank | zero | one
  deriving DecidableEq, Repr

inductive Move where
  | left | stay | right
  deriving DecidableEq, Repr

def Symbol.index : Symbol → Nat
  | .blank => 0
  | .zero => 1
  | .one => 2

def Move.offset : Move → Int
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A transition can only write the scanned cells and move the three heads.
`next = none` halts after performing these writes and moves. -/
structure Rule where
  next : Option Nat
  write : Fin 3 → Symbol
  move : Fin 3 → Move

/-- State-major transition table, with 27 rules per state. The scanned symbols
select rule `9*s₀ + 3*s₁ + s₂` within that state. -/
abbrev Program := List Rule

/-- This is a code-size limit only. It puts no bound on tapes or input dimensions. -/
def maxStates : Nat := 4096

def Program.Valid (program : Program) : Prop :=
  0 < program.length ∧
  program.length % 27 = 0 ∧
  program.length ≤ 27 * maxStates ∧
  ∀ rule ∈ program, ∀ q, rule.next = some q → q < program.length / 27

inductive Control where
  | running (state : Nat)
  | halted
  | faulted
  deriving DecidableEq, Repr

structure Configuration where
  control : Control
  heads : Fin 3 → Int
  tapes : Fin 3 → Int → Symbol

def scannedIndex (state : Configuration) : Nat :=
  9 * (state.tapes 0 (state.heads 0)).index +
  3 * (state.tapes 1 (state.heads 1)).index +
      (state.tapes 2 (state.heads 2)).index

/-- The only execution primitive. Missing transitions fault. Halted and faulted
states are absorbing, so reaching halt after `t` steps means halting within `t`.
There are no arithmetic oracles, external calls, or submitter-defined operations. -/
def step (program : Program) (state : Configuration) : Configuration :=
  match state.control with
  | .running q =>
    match program[27 * q + scannedIndex state]? with
    | none => { state with control := .faulted }
    | some rule =>
      { control := match rule.next with
          | none => .halted
          | some next => .running next
        heads := fun k => state.heads k + (rule.move k).offset
        tapes := fun k position =>
          if position = state.heads k then rule.write k else state.tapes k position }
  | .halted | .faulted => state

/-- Exactly `steps` applications of the fixed transition function. -/
def run (program : Program) : Nat → Configuration → Configuration
  | 0, state => state
  | steps + 1, state => run program steps (step program state)

end HermiteSVP
