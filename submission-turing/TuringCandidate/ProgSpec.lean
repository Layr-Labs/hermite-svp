import TuringCandidate.Defs
import TuringCandidate.Prog
import TuringCandidate.Sem
import TuringCandidate.Hoare

/-!
# How program memory represents the algorithm's data

Predicates relating a language state to the abstract objects of `Defs.lean`.
-/

namespace HermiteSVP.Candidate

variable {n : ℕ}

/-- Region `r` holds the vector `v` in cells `0, …, n-1`. -/
def VecAt (s : LState) (r : ℕ) (v : Vec n) : Prop :=
  ∀ i : Fin n, s.mem r (i : ℤ) = v i

/-- The table region holds the list `V` at parity `par`:
coordinate `i` of entry `e` is cell `2 (e n + i) + par`. -/
def TableAt (s : LState) (par : ℤ) (V : List (Vec n)) : Prop :=
  ∀ (e : ℕ) (h : e < V.length) (i : Fin n),
    s.mem R.tab (2 * ((e : ℤ) * n + i) + par) = V[e] i

/-- The constants and the dimension. -/
def Consts (s : LState) (n : ℕ) : Prop :=
  s.get R.zero = 0 ∧ s.get R.one = 1 ∧ s.get R.two = 2 ∧ s.get R.n = n

/-- The column array holds the basis: coordinate `i` of column `j` is cell `j n + i`. -/
def ColsAt (s : LState) (cols : ℕ → Vec n) : Prop :=
  ∀ (j : ℕ) (i : Fin n), j < n → s.mem R.cols ((j : ℤ) * n + i) = cols j i

/-- The current table is `V`. -/
def TableState (s : LState) (V : List (Vec n)) : Prop :=
  (s.get R.par = 0 ∨ s.get R.par = 1) ∧ s.get R.count = V.length ∧ TableAt s (s.get R.par) V

/-! ## Component statements -/

/-- Regions the slicer may modify. -/
abbrev slicerRegs : List ℕ :=
  [R.idx, R.ma, R.mb, R.mh, R.md, R.mp, R.i, R.x, R.u, R.v, R.ss, R.sc, R.d, R.go, R.e, R.p,
   R.pp, R.first, R.a, R.dd, R.aa, R.sg, R.bn, R.bd, R.bq, R.bs, R.w, R.take, R.cf, R.t]

/-- Instruction budget of one slicer call. -/
def slicerCost (n len k X : ℕ) : ℕ :=
  4000 * (n + 1) * (len + 1) * (2 ^ k + 1) * (Nat.size (n * X) + 2) ^ 2

/-- The slicer code computes `slicer V k u` from the vector in region `r`,
leaving it in region `t`, given a table of a lattice with `k` generators. -/
def SlicerSpec : Prop :=
  ∀ {n : ℕ} (_ : 0 < n) {G : ℕ → Vec n} {k : ℕ} {V : List (Vec n)} (_ : IsTable (lat G k) V)
    (u : Vec n) (X : ℕ) (_ : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ X) (_ : ∀ i, (u i).natAbs ≤ X)
    (s : LState) (_ : Consts s n) (_ : TableState s V) (_ : VecAt s R.r u),
    ∃ s' t, Exec procedures slicerS s s' t ∧ VecAt s' R.t (slicer V k u) ∧
      Frame slicerRegs s s' ∧ t ≤ slicerCost n V.length k X

/-- The rank loop: builds the table of the whole lattice. -/
def tablesS : Stmt :=
  .const1 R.k ;; clear R.kb ;; .assign R.twok R.two ;; .assign R.rk R.n ;;
  .while (.nz R.rk)
    (makeRank ;; inc R.k ;; .add R.kb R.kb R.n ;; .add R.twok R.twok R.twok ;; dec R.rk)

/-- Selection of the shortest entry and output. -/
def outputS : Stmt := findShortest ;; writeOutput

end HermiteSVP.Candidate
