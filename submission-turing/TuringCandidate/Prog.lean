import TuringCandidate.Lang

/-!
# The algorithm as a structured program

Variables are small region numbers; six regions hold arrays. The program reads
the encoded basis symbol by symbol, runs the table construction of `Defs.lean`,
and emits the canonical encoding of the shortest table entry.
-/

namespace HermiteSVP.Candidate

namespace R
-- reserved
abbrev idx := 0
abbrev zero := 1
-- multiplication temporaries
abbrev ma := 2
abbrev mb := 3
abbrev mh := 4
abbrev md := 5
abbrev mp := 6
-- constants
abbrev one := 7
abbrev two := 8
-- scalars
abbrev ell := 9
abbrev n := 10
abbrev sym := 11
abbrev cnt := 12
abbrev val := 13
abbrev pw := 14
abbrev sg := 15
abbrev i := 16
abbrev p := 17
abbrev ri := 18
abbrev rj := 19
abbrev x := 20
abbrev j := 21
abbrev k := 22
abbrev kb := 23
abbrev twok := 24
abbrev rk := 25
abbrev m := 26
abbrev c := 27
abbrev q := 28
abbrev cc := 29
abbrev y := 30
abbrev h := 31
abbrev d := 32
abbrev pp := 33
abbrev u := 34
abbrev v := 35
abbrev cand := 36
abbrev na := 37
abbrev nb := 38
abbrev count := 40
abbrev par := 41
abbrev e := 42
abbrev first := 43
abbrev bn := 44
abbrev bd := 45
abbrev bq := 46
abbrev bs := 47
abbrev a := 48
abbrev dd := 49
abbrev aa := 50
abbrev w := 51
abbrev take := 52
abbrev cf := 53
abbrev go := 54
abbrev ss := 55
abbrev sc := 56
abbrev bp := 57
-- arrays
abbrev cols := 58
abbrev t := 59
abbrev r := 60
abbrev ca := 61
abbrev g := 62
abbrev tab := 63
end R

open Stmt

def inc (x : ℕ) : Stmt := .add x x R.one
def dec (x : ℕ) : Stmt := .sub x x R.one
def clear (x : ℕ) : Stmt := .assign x R.zero
def negate (x : ℕ) : Stmt := .sub x R.zero x

/-- Procedure 0: `mp := ma * mb`, by shift and add. Clobbers `ma`, `mb`, `mh`, `md`. -/
def mulBody : Stmt :=
  .ite (.neg R.mb) (negate R.ma ;; negate R.mb) .skip ;;
  clear R.mp ;;
  .while (.nz R.mb)
    (.half R.mh R.mb ;; .sub R.md R.mb R.mh ;; .sub R.md R.md R.mh ;;
     .ite (.nz R.md) (.add R.mp R.mp R.ma) .skip ;;
     .add R.ma R.ma R.ma ;; .assign R.mb R.mh)

/-- `x := y * z`. Clobbers the multiplication temporaries. -/
def mulS (x y z : ℕ) : Stmt :=
  .assign R.ma y ;; .assign R.mb z ;; .call 0 ;; .assign x R.mp

/-- Run `body` `n` times with `i` counting up from zero, using counter `x`. -/
def forN (body : Stmt) : Stmt :=
  clear R.i ;; .assign R.x R.n ;;
  .while (.nz R.x) (body ;; inc R.i ;; dec R.x)

/-- `val :=` the next encoded natural number; `ell` counts the symbols read. -/
def readNat : Stmt :=
  clear R.cnt ;; .inp R.sym ;; inc R.ell ;;
  .while (.nz R.sym) (inc R.cnt ;; .inp R.sym ;; inc R.ell) ;;
  clear R.val ;; .const1 R.pw ;;
  .while (.nz R.cnt)
    (.inp R.sym ;; inc R.ell ;;
     .ite (.nz R.sym) (.add R.val R.val R.pw) .skip ;;
     .add R.pw R.pw R.pw ;; dec R.cnt)

/-- Read the dimension and the matrix; entry `(i, j)` goes to `cols[j*n + i]`. -/
def readInput : Stmt :=
  readNat ;; .assign R.n R.val ;;
  clear R.i ;; .assign R.ri R.n ;;
  .while (.nz R.ri)
    (.assign R.p R.i ;; .assign R.rj R.n ;;
     .while (.nz R.rj)
       (.inp R.sg ;; inc R.ell ;; readNat ;;
        .ite (.nz R.sg) (negate R.val) .skip ;;
        .put R.cols R.p R.val ;;
        .add R.p R.p R.n ;; dec R.rj) ;;
     inc R.i ;; dec R.ri)

/-- `j := 8 * ell^2`. -/
def computeJ : Stmt :=
  mulS R.j R.ell R.ell ;; .add R.j R.j R.j ;; .add R.j R.j R.j ;; .add R.j R.j R.j

/-- Fold over the current table: the entry maximizing `|⟨t,v⟩| / ‖v‖²`.
Leaves its ratio in `bn / bd`, its position in `bq`, and the sign in `bs`. -/
def findBest : Stmt :=
  .assign R.e R.count ;; .assign R.p R.par ;; .const1 R.first ;;
  .while (.nz R.e)
    (clear R.a ;; clear R.dd ;; .assign R.pp R.p ;;
     forN
       (.get R.u R.t R.i ;; .get R.v R.tab R.pp ;;
        mulS R.w R.u R.v ;; .add R.a R.a R.w ;;
        mulS R.w R.v R.v ;; .add R.dd R.dd R.w ;;
        .add R.pp R.pp R.two) ;;
     .ite (.neg R.a) (.sub R.aa R.zero R.a ;; .sub R.sg R.zero R.one)
       (.assign R.aa R.a ;; .assign R.sg R.one) ;;
     .ite (.nz R.first) (.const1 R.take)
       (mulS R.w R.bn R.dd ;; mulS R.u R.aa R.bd ;; .sub R.w R.w R.u ;;
        .ite (.neg R.w) (.const1 R.take) (clear R.take)) ;;
     .ite (.nz R.take)
       (.assign R.bn R.aa ;; .assign R.bd R.dd ;; .assign R.bq R.p ;; .assign R.bs R.sg) .skip ;;
     clear R.first ;; .assign R.p R.pp ;; dec R.e)

/-- One attempted reduction at scale `sc`; sets `go` when `t` changed. -/
def tryStep : Stmt :=
  clear R.go ;;
  .ite (.nz R.count)
    (findBest ;;
     mulS R.w R.sc R.bd ;; .sub R.w R.w R.bn ;; .sub R.w R.w R.bn ;;
     .ite (.neg R.w)
       (.ite (.neg R.bs) (.sub R.cf R.zero R.sc) (.assign R.cf R.sc) ;;
        .assign R.pp R.bq ;;
        forN
          (.get R.v R.tab R.pp ;; mulS R.w R.v R.cf ;;
           .get R.u R.t R.i ;; .sub R.u R.u R.w ;; .put R.t R.i R.u ;;
           .add R.pp R.pp R.two) ;;
        .const1 R.go)
       .skip)
    .skip

/-- `t :=` a shortest vector of `r + 2L`, using the current table. -/
def slicerS : Stmt :=
  clear R.ss ;;
  forN
    (.get R.u R.r R.i ;; .put R.t R.i R.u ;;
     .ite (.neg R.u) (.sub R.ss R.ss R.u) (.add R.ss R.ss R.u)) ;;
  .const1 R.sc ;; .sub R.d R.sc R.ss ;;
  .while (.neg R.d) (.add R.sc R.sc R.sc ;; .sub R.d R.sc R.ss) ;;
  .sub R.d R.sc R.one ;;
  .while (.nz R.d)
    (.const1 R.go ;;
     .while (.nz R.go) tryStep ;;
     .half R.sc R.sc ;; .sub R.d R.sc R.one)

/-- `r := rep(c)` for the generators `cols[0..k-2]` and `g`. -/
def makeRep : Stmt :=
  forN (.put R.r R.i R.zero) ;;
  .assign R.cc R.c ;; clear R.p ;; .sub R.y R.k R.one ;;
  .while (.nz R.y)
    (.half R.h R.cc ;; .sub R.d R.cc R.h ;; .sub R.d R.d R.h ;;
     .ite (.nz R.d)
       (.assign R.pp R.p ;;
        forN (.get R.u R.r R.i ;; .get R.v R.cols R.pp ;; .add R.u R.u R.v ;;
              .put R.r R.i R.u ;; inc R.pp))
       .skip ;;
     .add R.p R.p R.n ;; .assign R.cc R.h ;; dec R.y) ;;
  .ite (.nz R.cc)
    (forN (.get R.u R.r R.i ;; .get R.v R.g R.i ;; .add R.u R.u R.v ;; .put R.r R.i R.u))
    .skip

/-- One table entry: the shorter of `slicer(r)` and `slicer(r - 2g)`, appended at `q`. -/
def makeEntry : Stmt :=
  makeRep ;;
  .assign R.cand R.two ;;
  .while (.nz R.cand)
    (slicerS ;; dec R.cand ;;
     .ite (.nz R.cand)
       (forN (.get R.u R.t R.i ;; .put R.ca R.i R.u ;;
              .get R.u R.r R.i ;; .get R.v R.g R.i ;; .sub R.u R.u R.v ;; .sub R.u R.u R.v ;;
              .put R.r R.i R.u))
       .skip) ;;
  clear R.na ;; clear R.nb ;;
  forN (.get R.u R.ca R.i ;; mulS R.v R.u R.u ;; .add R.na R.na R.v ;;
        .get R.u R.t R.i ;; mulS R.v R.u R.u ;; .add R.nb R.nb R.v) ;;
  .sub R.d R.nb R.na ;;
  forN (.ite (.neg R.d) (.get R.u R.t R.i) (.get R.u R.ca R.i) ;;
        .put R.tab R.q R.u ;; .add R.q R.q R.two)

/-- A new table at the other parity, from the current one. -/
def makeTable : Stmt :=
  .const1 R.c ;; .sub R.q R.one R.par ;; .sub R.d R.c R.twok ;;
  .while (.nz R.d) (makeEntry ;; inc R.c ;; .sub R.d R.c R.twok) ;;
  .sub R.count R.twok R.one ;; .sub R.par R.one R.par

/-- All tower levels of one rank. -/
def makeRank : Stmt :=
  .assign R.p R.kb ;;
  forN (.get R.u R.cols R.p ;; .put R.g R.i R.u ;; inc R.p) ;;
  .assign R.y R.j ;;
  .while (.nz R.y)
    (forN (.get R.u R.g R.i ;; .add R.u R.u R.u ;; .put R.g R.i R.u) ;; dec R.y) ;;
  .add R.m R.j R.one ;;
  .while (.nz R.m)
    (makeTable ;;
     forN (.get R.u R.g R.i ;; .half R.u R.u ;; .put R.g R.i R.u) ;;
     dec R.m)

/-- Position `bp` of the first shortest entry of the final table. -/
def findShortest : Stmt :=
  .assign R.p R.par ;; .assign R.bp R.par ;; .assign R.e R.count ;; .const1 R.first ;;
  .while (.nz R.e)
    (clear R.dd ;; .assign R.pp R.p ;;
     forN (.get R.v R.tab R.pp ;; mulS R.u R.v R.v ;; .add R.dd R.dd R.u ;;
           .add R.pp R.pp R.two) ;;
     .ite (.nz R.first) (.const1 R.take)
       (.sub R.w R.dd R.bn ;; .ite (.neg R.w) (.const1 R.take) (clear R.take)) ;;
     .ite (.nz R.take) (.assign R.bn R.dd ;; .assign R.bp R.p) .skip ;;
     clear R.first ;; .assign R.p R.pp ;; dec R.e)

/-- Emit the canonical signed encoding of each coordinate of the entry at `bp`. -/
def writeOutput : Stmt :=
  .assign R.p R.bp ;;
  forN
    (.get R.v R.tab R.p ;;
     .ite (.neg R.v) (.out R.one ;; negate R.v) (.out R.zero) ;;
     .assign R.y R.v ;; .while (.nz R.y) (.out R.one ;; .half R.y R.y) ;;
     .out R.zero ;;
     .assign R.y R.v ;;
     .while (.nz R.y)
       (.half R.h R.y ;; .sub R.d R.y R.h ;; .sub R.d R.d R.h ;; .out R.d ;; .assign R.y R.h) ;;
     .add R.p R.p R.two)

/-- The program, parameterized by how `j` is chosen (for testing). -/
def algorithmWith (chooseJ : Stmt) : Stmt :=
  .const1 R.one ;; .add R.two R.one R.one ;;
  readInput ;;
  chooseJ ;;
  .const1 R.k ;; clear R.kb ;; .assign R.twok R.two ;; .assign R.rk R.n ;;
  .while (.nz R.rk)
    (makeRank ;; inc R.k ;; .add R.kb R.kb R.n ;; .add R.twok R.twok R.twok ;; dec R.rk) ;;
  findShortest ;;
  writeOutput

def algorithm : Stmt := algorithmWith computeJ

def procedures : List Stmt := [mulBody]

def vmProgram : List Instr := compileProgram algorithm procedures

end HermiteSVP.Candidate
