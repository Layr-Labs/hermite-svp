import TuringCandidate.Micro
import TuringCandidate.Vm

/-!
# The interpreter microprogram

The submitted Turing machine: it copies the input aside, writes the text of a
register-machine program on tape 0, and then interprets that program.

Tape roles while interpreting.

* Tape 0: the program text, seven symbols per instruction; the head rests on
  the first symbol of the current instruction.
* Tape 1: the output from cell 0 rightwards; cell -1 blank; the accumulator in
  cells -2, -3, … (least significant bit at -2, sign symbol last). The head
  rests on cell -2. During one instruction a scratch copy of the instruction's
  region code may sit to the left of the accumulator, after one blank cell.
* Tape 2: cells -1 and 0 blank; the unread input, reversed, at -2, -3, …;
  the memory log from cell 1, each entry `value ␣ key ␣`; the head rests on the
  first blank cell after the log.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-! ## Text and log encodings -/

def Op.index : Op → ℕ
  | .load => 0 | .store => 1 | .add => 2 | .sub => 3 | .get => 4 | .put => 5
  | .half => 6 | .one => 7 | .jz => 8 | .jneg => 9 | .jmpf => 10 | .jmpb => 11
  | .label => 12 | .insym => 13 | .outsym => 14 | .halt => 15 | .call => 16 | .ret => 17

/-- Seven symbols: opcode `o₂ o₁ o₀` (the first never blank), argument `a₃ a₂ a₁ a₀`. -/
def encodeInstr (i : Instr) : List Symbol :=
  [if i.op.index < 9 then .zero else .one,
   codeSym (i.op.index % 9 / 3), codeSym (i.op.index % 3),
   codeSym (i.arg / 27 % 3), codeSym (i.arg / 9 % 3), codeSym (i.arg / 3 % 3), codeSym (i.arg % 3)]

def encodeText (prog : List Instr) : List Symbol :=
  prog.flatMap encodeInstr

/-- Two-bit code of a ternary digit, as written in the log. -/
def pairHi : Symbol → Symbol
  | .one => .one
  | _ => .zero

def pairLo : Symbol → Symbol
  | .zero => .one
  | _ => .zero

/-- Eight bits naming a region: the pairs of `a₀, a₁, a₂, a₃`. -/
def regionBits (r : ℕ) : List Symbol :=
  (List.range 4).flatMap fun j => [pairHi (codeSym (r / 3 ^ j % 3)), pairLo (codeSym (r / 3 ^ j % 3))]

/-- Canonical two's-complement digits, least significant first, sign symbol last. -/
def canon (z : ℤ) : List Symbol :=
  if z = 0 then [.zero]
  else if z = -1 then [.one]
  else (if z % 2 = 0 then Symbol.zero else .one) :: canon (z / 2)
termination_by z.natAbs
decreasing_by omega

def encodeEntry (e : Entry) : List Symbol :=
  canon e.val ++ [.blank] ++ regionBits e.reg ++ canon e.idx ++ [.blank]

/-! ## Micro-instruction helpers -/

def Sym3.get (s : Sym3) : Fin 3 → Symbol
  | 0 => s.a
  | 1 => s.b
  | 2 => s.c

def Act.setW (a : Act) (k : Fin 3) (x : Symbol) : Act :=
  match k with
  | 0 => { a with w0 := x }
  | 1 => { a with w1 := x }
  | 2 => { a with w2 := x }

def Act.setM (a : Act) (k : Fin 3) (m : Move) : Act :=
  match k with
  | 0 => { a with m0 := m }
  | 1 => { a with m1 := m }
  | 2 => { a with m2 := m }

namespace Mc

abbrev L := Move.left
abbrev Rt := Move.right
abbrev bl := Symbol.blank
abbrev z := Symbol.zero
abbrev o := Symbol.one

def nop : MStmt := .act Act.noop
def mv (k : Fin 3) (m : Move) : MStmt := .act fun s => (Act.noop s).setM k m
def wr (k : Fin 3) (x : Symbol) : MStmt := .act fun s => (Act.noop s).setW k x
def wrmv (k : Fin 3) (x : Symbol) (m : Move) : MStmt :=
  .act fun s => ((Act.noop s).setW k x).setM k m
def mv2 (k₁ : Fin 3) (m₁ : Move) (k₂ : Fin 3) (m₂ : Move) : MStmt :=
  .act fun s => ((Act.noop s).setM k₁ m₁).setM k₂ m₂
/-- Copy the symbol under head `src` to tape `dst`, then move both heads. -/
def cp (src dst : Fin 3) (ms md : Move) : MStmt :=
  .act fun s => (((Act.noop s).setW dst (s.get src)).setM src ms).setM dst md
/-- As `cp`, also blanking the source cell. -/
def cpErase (src dst : Fin 3) (ms md : Move) : MStmt :=
  .act fun s => ((((Act.noop s).setW dst (s.get src)).setW src bl).setM src ms).setM dst md

def is (k : Fin 3) (x : Symbol) : Sym3 → Bool := fun s => decide (s.get k = x)
def isnt (k : Fin 3) (x : Symbol) : Sym3 → Bool := fun s => decide (s.get k ≠ x)

/-- `n` copies of `s` in sequence (`n ≥ 1`; `seqN 0 s` is a single no-op). -/
def seqN : ℕ → MStmt → MStmt
  | 0, _ => nop
  | 1, s => s
  | n + 2, s => s ;; seqN (n + 1) s

/-- Move head `k` in direction `m` until it scans a blank. -/
def scanTo (k : Fin 3) (m : Move) : MStmt := .while (isnt k bl) (mv k m)
/-- Move head `k` in direction `m` while it scans a blank. -/
def skipBl (k : Fin 3) (m : Move) : MStmt := .while (is k bl) (mv k m)

/-! ## Tape 1: accumulator and scratch -/

/-- From anywhere in the accumulator (or on the blank just left of it) to cell -2. -/
def homeA : MStmt := scanTo 1 Rt ;; mv 1 L

/-- Blank everything from the head leftwards up to the first blank, then go home.
Requires at least one nonblank accumulator cell to the right of the erased run. -/
def trimHome : MStmt :=
  .while (isnt 1 bl) (wrmv 1 bl L) ;; mv 1 Rt ;; skipBl 1 Rt ;; homeA

def setAZero : MStmt := wrmv 1 z L ;; trimHome
def setAOne : MStmt := wrmv 1 o L ;; wrmv 1 z L ;; trimHome

/-- Read the four argument symbols on tape 0 and write their region code to
the left of the accumulator. Tape 1 starts at -2 and ends on the leftmost
scratch cell; tape 0 advances to the next instruction. -/
def loadRegion : MStmt :=
  scanTo 1 L ;;
  seqN 4
    (mv 1 L ;;
     (.act fun s => ((Act.noop s).setW 1 (pairLo s.a)).setM 1 L) ;;
     (.act fun s => ((Act.noop s).setW 1 (pairHi s.a)).setM 0 Rt))

/-- Scratch code of region zero (the index register), without using tape 0. -/
def zeroRegion : MStmt :=
  scanTo 1 L ;; mv 1 L ;; seqN 8 (wrmv 1 z L) ;; mv 1 Rt

/-- Erase the scratch. Tape 1 starts on the blank between scratch and accumulator. -/
def eraseScratch : MStmt := mv 1 L ;; trimHome

/-! ## Tape 2: the log -/

/-- From inside a key (or on the blank left of it) to the last cell of the previous key. -/
def skipEntry : MStmt := scanTo 2 L ;; mv 2 L ;; scanTo 2 L ;; mv 2 L

/-- To the first blank after the log, from any cell that is not past it. -/
def seekEnd : MStmt :=
  scanTo 2 Rt ;; mv 2 Rt ;; .while (isnt 2 bl) (scanTo 2 Rt ;; mv 2 Rt)

/-- Compare the scratch (tape 1, leftwards from its last cell) with the region
part of a key (tape 2, leftwards). On a match tape 2 stops on the blank left
of the key; otherwise it goes to the previous entry. `back` returns tape 1
from the blank left of the scratch (or from inside it via `backIn`). -/
def regionCmp (back backIn : MStmt) : MStmt :=
  .while (fun s => decide (s.b ≠ bl) && decide (s.b = s.c)) (mv2 1 L 2 L) ;;
  .ite (is 1 bl)
    (.ite (is 2 bl) back (back ;; skipEntry))
    (backIn ;; skipEntry)

/-- Find the newest entry whose key is `scratch ++ [zero]`. Tape 1 starts on
the leftmost scratch cell and ends on the blank right of the scratch; tape 2
starts on the last cell of the newest key and ends on the blank left of the
matching key, or on cell -1. -/
def findStatic : MStmt :=
  scanTo 1 Rt ;; mv 1 L ;;
  .while (isnt 2 bl)
    (.ite (is 2 z)
      (mv 2 L ;;
       regionCmp (mv 1 Rt ;; scanTo 1 Rt ;; mv 1 L) (scanTo 1 Rt ;; mv 1 L))
      skipEntry) ;;
  mv 1 Rt

/-- Find the newest entry whose key is `scratch ++ canon acc`. Tape 1 starts on
the leftmost scratch cell and ends on the blank right of the scratch. -/
def findDyn : MStmt :=
  scanTo 1 Rt ;; mv 1 Rt ;;
  .while (isnt 2 bl)
    (.while (fun s => decide (s.b ≠ bl) && decide (s.b = s.c)) (mv2 1 Rt 2 L) ;;
     .ite (is 1 bl)
       (mv 1 L ;; scanTo 1 L ;; mv 1 L ;;
        regionCmp (mv 1 Rt ;; scanTo 1 Rt ;; mv 1 Rt) (scanTo 1 Rt ;; mv 1 Rt))
       (scanTo 1 L ;; mv 1 Rt ;; skipEntry)) ;;
  mv 1 L

/-- From the end of the log to the last cell of the newest key. -/
def toLastKey : MStmt := mv 2 L ;; mv 2 L

/-- After a search: run `found` with tape 2 on the first cell of the value,
or `missing` with tape 2 on cell 0. -/
def afterFind (found missing : MStmt) : MStmt :=
  mv 2 Rt ;;
  .ite (is 2 bl) missing (mv 2 L ;; mv 2 L ;; scanTo 2 L ;; mv 2 Rt ;; found)

/-- Overwrite the accumulator with the value under tape 2. -/
def copyValue : MStmt := .while (isnt 2 bl) (cp 2 1 Rt L) ;; trimHome

/-- Append the accumulator's digits at the end of the log. -/
def appendAcc : MStmt := .while (isnt 1 bl) (cp 1 2 L Rt) ;; mv 1 Rt ;; homeA

/-! ## Arithmetic on the accumulator -/

def bitOf (s : Symbol) : ℕ := if s = .one then 1 else 0
def symOfBit (n : ℕ) : Symbol := if n % 2 = 1 then .one else .zero

/-- Automaton state numbers of the adder. -/
def adP1 (c la lb : ℕ) : ℕ := 1 + 4 * c + 2 * la + lb
def adP2a (c sb la : ℕ) : ℕ := 9 + 4 * c + 2 * sb + la
def adP2b (c sa lb : ℕ) : ℕ := 17 + 4 * c + 2 * sa + lb

/-- Add (or, with `neg`, subtract) the value under tape 2 into the accumulator,
digit by digit with sign extension. Ends with tape 1 on the new sign cell. -/
def adderStep (neg : Bool) (q : ℕ) (s : Sym3) : Act × Option ℕ :=
  let bv : Symbol → ℕ := fun x => if neg then 1 - bitOf x else bitOf x
  let both (c la lb : ℕ) : Act × Option ℕ :=
    if s.b ≠ .blank ∧ s.c ≠ .blank then
      let t := bitOf s.b + bv s.c + c
      (⟨s.a, symOfBit t, s.c, .stay, .left, .right⟩, some (adP1 (t / 2) (bitOf s.b) (bv s.c)))
    else if s.b ≠ .blank then
      let t := bitOf s.b + lb + c
      (⟨s.a, symOfBit t, s.c, .stay, .left, .stay⟩, some (adP2a (t / 2) lb (bitOf s.b)))
    else if s.c ≠ .blank then
      let t := la + bv s.c + c
      (⟨s.a, symOfBit t, s.c, .stay, .left, .right⟩, some (adP2b (t / 2) la (bv s.c)))
    else (⟨s.a, symOfBit (la + lb + c), s.c, .stay, .stay, .stay⟩, none)
  if q = 0 then both (if neg then 1 else 0) 0 0
  else if q < 9 then both ((q - 1) / 4) ((q - 1) / 2 % 2) ((q - 1) % 2)
  else if q < 17 then
    let c := (q - 9) / 4
    let sb := (q - 9) / 2 % 2
    let la := (q - 9) % 2
    if s.b ≠ .blank then
      let t := bitOf s.b + sb + c
      (⟨s.a, symOfBit t, s.c, .stay, .left, .stay⟩, some (adP2a (t / 2) sb (bitOf s.b)))
    else (⟨s.a, symOfBit (la + sb + c), s.c, .stay, .stay, .stay⟩, none)
  else
    let c := (q - 17) / 4
    let sa := (q - 17) / 2 % 2
    let lb := (q - 17) % 2
    if s.c ≠ .blank then
      let t := sa + bv s.c + c
      (⟨s.a, symOfBit t, s.c, .stay, .left, .right⟩, some (adP2b (t / 2) sa (bv s.c)))
    else (⟨s.a, symOfBit (sa + lb + c), s.c, .stay, .stay, .stay⟩, none)

def adder (neg : Bool) : MStmt := .auto 25 (adderStep neg)

/-- Remove redundant leading digits. Tape 1 starts on the sign cell (symbol `s`). -/
def trimLoop (s : Symbol) : MStmt :=
  mv 1 Rt ;; .while (is 1 s) (mv 1 L ;; wr 1 bl ;; mv 1 Rt ;; mv 1 Rt)

def normalize : MStmt :=
  .ite (is 1 z) (trimLoop z) (trimLoop o) ;; homeA

/-- Halve the accumulator (drop the lowest digit). -/
def halve : MStmt :=
  mv 1 L ;;
  .ite (is 1 bl) (mv 1 Rt)
    (.while (isnt 1 bl)
       (.ite (is 1 z) (mv 1 Rt ;; wr 1 z ;; mv 1 L ;; mv 1 L)
          (mv 1 Rt ;; wr 1 o ;; mv 1 L ;; mv 1 L)) ;;
     mv 1 Rt ;; wrmv 1 bl Rt ;; homeA)

/-! ## Jumps -/

def skipArg : MStmt := seqN 4 (mv 0 Rt)

/-- Copy the argument to a stash after the log, behind a `one` marker. -/
def stash : MStmt :=
  wrmv 2 o Rt ;; seqN 4 (cp 0 2 Rt Rt) ;; seqN 5 (mv 2 L)

def eraseStash : MStmt := mv 2 L ;; seqN 4 (wrmv 2 bl L) ;; wr 2 bl

/-- Compare `i` remaining argument symbols of a candidate label with the stash.
On a match the stash is erased; otherwise tape 0 moves by `miss j`, where `j`
symbols of the argument were consumed, and tape 2 returns to the marker. -/
def argCmp (miss : ℕ → MStmt) : ℕ → MStmt
  | 0 => eraseStash
  | i + 1 =>
    .ite (fun s => decide (s.a = s.c)) (mv2 0 Rt 2 Rt ;; argCmp miss i)
      (miss (3 - i) ;; seqN (4 - i) (mv 2 L))

/-- Test whether the instruction under tape 0 is `label` with the stashed
argument. `miss j` must move tape 0 from offset `j` to the next candidate. -/
def candidate (miss : ℕ → MStmt) : MStmt :=
  .ite (is 0 o)
    (mv 0 Rt ;;
     .ite (is 0 z)
       (mv 0 Rt ;;
        .ite (is 0 bl) (mv2 0 Rt 2 Rt ;; argCmp (fun j => miss (3 + j)) 4) (miss 2))
       (miss 1))
    (miss 0)

/-- Jump to just after the next `label` with this instruction's argument. -/
def jumpFwd : MStmt :=
  stash ;; .while (is 2 o) (candidate fun j => seqN (7 - j) (mv 0 Rt))

/-- Jump to just after the previous `label` with this instruction's argument. -/
def jumpBwd : MStmt :=
  stash ;; seqN 14 (mv 0 L) ;; .while (is 2 o) (candidate fun j => seqN (7 + j) (mv 0 L))

/-! ## The instruction cycle -/

/-- Emit one output symbol and return to the accumulator. -/
def emit (x : Symbol) : MStmt :=
  mv 1 Rt ;; mv 1 Rt ;; scanTo 1 Rt ;; wr 1 x ;; scanTo 1 L ;; mv 1 L

/-- Code for opcode number `i`; tape 0 is on the first argument symbol. -/
def opCode : ℕ → MStmt
  | 0 => -- load
    loadRegion ;; toLastKey ;; findStatic ;; eraseScratch ;; afterFind copyValue setAZero ;; seekEnd
  | 1 => -- store
    appendAcc ;; mv 2 Rt ;; loadRegion ;; .while (isnt 1 bl) (cp 1 2 Rt Rt) ;;
    wrmv 2 z Rt ;; mv 2 Rt ;; eraseScratch
  | 2 => -- add
    loadRegion ;; toLastKey ;; findStatic ;; eraseScratch ;; afterFind (adder false ;; normalize) nop ;; seekEnd
  | 3 => -- sub
    loadRegion ;; toLastKey ;; findStatic ;; eraseScratch ;; afterFind (adder true ;; normalize) nop ;; seekEnd
  | 4 => -- get
    loadRegion ;; toLastKey ;; findDyn ;; eraseScratch ;; afterFind copyValue setAZero ;; seekEnd
  | 5 => -- put
    appendAcc ;; mv 2 L ;; scanTo 2 L ;; mv 2 L ;;
    zeroRegion ;; findStatic ;; eraseScratch ;; afterFind copyValue setAZero ;; seekEnd ;;
    loadRegion ;; .while (isnt 1 bl) (cp 1 2 Rt Rt) ;; mv 1 Rt ;; homeA ;;
    .while (isnt 1 bl) (cp 1 2 L Rt) ;; mv 2 Rt ;; eraseScratch
  | 6 => halve ;; skipArg
  | 7 => setAOne ;; skipArg
  | 8 => -- jz
    .ite (is 1 z)
      (mv 1 L ;; .ite (is 1 bl) (mv 1 Rt ;; jumpFwd) (mv 1 Rt ;; skipArg))
      skipArg
  | 9 => -- jneg
    scanTo 1 L ;; mv 1 Rt ;; .ite (is 1 o) (homeA ;; jumpFwd) (homeA ;; skipArg)
  | 10 => jumpFwd
  | 11 => jumpBwd
  | 12 => skipArg
  | 13 => -- insym
    mv 2 L ;; mv 2 L ;; .while (isnt 2 bl) (scanTo 2 L ;; mv 2 L) ;;
    mv 2 L ;; skipBl 2 L ;;
    .ite (is 2 z) (wr 2 bl ;; setAZero) (wr 2 bl ;; setAOne) ;;
    mv 2 Rt ;; skipBl 2 Rt ;; seekEnd ;; skipArg
  | 14 => -- outsym
    .ite (is 1 z)
      (mv 1 L ;; .ite (is 1 bl) (mv 1 Rt ;; emit z) (mv 1 Rt ;; emit o))
      (emit o) ;;
    skipArg
  | 15 => -- halt: erase the accumulator; the main loop then stops
    .while (isnt 1 bl) (wrmv 1 bl L)
  | 16 => -- call: mark this instruction, then jump forward
    seqN 3 (mv 0 L) ;; wr 0 bl ;; seqN 3 (mv 0 Rt) ;; jumpFwd
  | _ => -- ret: back to the marked call, restore it, continue after it
    seqN 10 (mv 0 L) ;; .while (isnt 0 bl) (seqN 7 (mv 0 L)) ;; wr 0 o ;; seqN 7 (mv 0 Rt)

/-- Branch three ways on the symbol under tape 0, moving past it. -/
def sw3 (b zr on : MStmt) : MStmt :=
  .ite (is 0 bl) (mv 0 Rt ;; b) (.ite (is 0 z) (mv 0 Rt ;; zr) (mv 0 Rt ;; on))

/-- Decode the opcode and run its code. -/
def cycle : MStmt :=
  let third (i : ℕ) : MStmt := sw3 (opCode i) (opCode (i + 1)) (opCode (i + 2))
  let half (i : ℕ) : MStmt := sw3 (third i) (third (i + 3)) (third (i + 6))
  .ite (is 0 z) (mv 0 Rt ;; half 0) (mv 0 Rt ;; half 9)

/-! ## Start-up -/

/-- Move the input to tape 2 (reversed, from cell -2 leftwards), start the log
with one dummy entry, and set the accumulator to zero. -/
def initTapes : MStmt :=
  mv 2 L ;; mv 2 L ;;
  .while (isnt 0 bl) (cpErase 0 2 Rt L) ;;
  mv 2 Rt ;; scanTo 2 Rt ;; mv 2 Rt ;; mv 2 Rt ;;
  wrmv 2 z Rt ;; mv 2 Rt ;; seqN 9 (wrmv 2 z Rt) ;; mv 2 Rt ;;
  mv 1 L ;; mv 1 L ;; wr 1 z ;;
  mv 0 Rt

/-- Write three symbol lists in parallel, one per tape, for the length of the
first list; the others are padded with blanks. -/
def writeAll : List Symbol → List Symbol → List Symbol → MStmt
  | [], _, _ => nop
  | [a], bs, cs => .act fun _ => ⟨a, bs.headD bl, cs.headD bl, .right, .right, .right⟩
  | a :: a' :: as, bs, cs =>
    (.act fun _ => ⟨a, bs.headD bl, cs.headD bl, .right, .right, .right⟩) ;;
      writeAll (a' :: as) bs.tail cs.tail

/-- Move a block of instructions from tape `k` to the end of the text on tape 0.
Tape `k` starts at most two instruction slots past the end of its block. -/
def mergeFrom (k : Fin 3) : MStmt :=
  seqN 7 (mv k L) ;; .while (is k bl) (seqN 7 (mv k L)) ;;
  .while (isnt k bl) (seqN 7 (mv k L)) ;; seqN 7 (mv k Rt) ;;
  .while (isnt k bl) (seqN 7 (cpErase k 0 Rt Rt)) ;;
  mv k L ;; skipBl k L

/-- Write the program text on tape 0 and return every head to its rest position.
The text is written in three parallel blocks and then joined; the first block
is the longest. Needs at least three instructions. -/
def loadText (prog : List Instr) : MStmt :=
  let m := prog.length / 3
  let m' := prog.length - 2 * m
  mv 1 Rt ;; mv 1 Rt ;; seqN 7 (mv 2 Rt) ;;
  writeAll (encodeText (prog.take m')) (encodeText ((prog.drop m').take m))
    (encodeText (prog.drop (m' + m))) ;;
  mergeFrom 1 ;;
  mergeFrom 2 ;; mv 2 Rt ;; mv 2 Rt ;;
  seqN 7 (mv 0 L) ;; .while (isnt 0 bl) (seqN 7 (mv 0 L)) ;; seqN 7 (mv 0 Rt)

/-- The whole machine for a given register-machine program. -/
def machine (prog : List Instr) : MStmt :=
  initTapes ;; loadText prog ;; .while (isnt 1 bl) cycle

end Mc

end HermiteSVP.Candidate
