import TuringCandidate.Hoare
import Challenge
import TuringCandidate.Rep

/-!
# Reading the input: `readNat` and `readInput`

Specifications of the two input-parsing fragments of `Prog.lean`, proved with the toolkit of
`Hoare.lean`. The loops are named (`readNatLoop1`, `readNatLoop2`, `readRowLoop`,
`readRowsLoop`) and specified separately, each by induction on the piece of input it consumes.
-/

namespace HermiteSVP.Candidate

open Stmt HermiteSVP

/-! ## The encodings as boolean lists -/

@[simp] theorem symBool_one : symBool Symbol.one = true := rfl
@[simp] theorem symBool_zero : symBool Symbol.zero = false := rfl
@[simp] theorem symBool_blank : symBool Symbol.blank = false := rfl

/-- The symbols of `encodeNat k`: a unary count of the binary digits, a zero, the digits. -/
theorem encodeNat_map_symBool (k : ℕ) :
    (encodeNat k).map symBool =
      List.replicate (Nat.digits 2 k).length true ++
        false :: (Nat.digits 2 k).map (fun d => decide (d ≠ 0)) := by
  have h : ∀ d : ℕ, symBool (if d = 0 then Symbol.zero else Symbol.one) = decide (d ≠ 0) := by
    intro d; by_cases hd : d = 0 <;> simp [hd]
  simp [encodeNat, List.map_replicate, Function.comp_def, h]

theorem encodeNat_length (k : ℕ) : (encodeNat k).length = 2 * (Nat.digits 2 k).length + 1 := by
  simp [encodeNat]; omega

theorem encodeInt_map_symBool (v : ℤ) :
    (encodeInt v).map symBool = decide (v < 0) :: (encodeNat v.natAbs).map symBool := by
  by_cases hv : v < 0 <;> simp [encodeInt, hv]

theorem encodeInt_length (v : ℤ) : (encodeInt v).length = (encodeNat v.natAbs).length + 1 := by
  simp [encodeInt]

theorem two_le_encodeInt_length (v : ℤ) : 2 ≤ (encodeInt v).length := by
  rw [encodeInt_length, encodeNat_length]; omega

theorem two_mul_length_le_flatMap_encodeInt (vs : List ℤ) :
    2 * vs.length ≤ (vs.flatMap encodeInt).length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have := two_le_encodeInt_length v
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-! ## `readNat` -/

/-- First loop of `readNat`: count the leading ones. -/
def readNatLoop1 : Stmt :=
  .while (.nz R.sym) (inc R.cnt ;; .inp R.sym ;; inc R.ell)

/-- Second loop of `readNat`: accumulate `cnt` binary digits, least significant first. -/
def readNatLoop2 : Stmt :=
  .while (.nz R.cnt)
    (.inp R.sym ;; inc R.ell ;;
     .ite (.nz R.sym) (.add R.val R.val R.pw) .skip ;;
     .add R.pw R.pw R.pw ;; dec R.cnt)

theorem readNat_eq :
    readNat = (clear R.cnt ;; .inp R.sym ;; inc R.ell ;; readNatLoop1 ;;
      clear R.val ;; .const1 R.pw ;; readNatLoop2) := rfl

/-- The unary loop. On entry the symbol just read is `b` (held in `sym`), and `b` followed by
the pending input is `m` ones, a zero, and `tl`. Costs exactly `11 * m + 3`. -/
theorem readNatLoop1_spec (m : ℕ) (tl : List Bool) (s : LState) (b : Bool)
    (hsym : s.get R.sym = if b then 1 else 0)
    (hinp : b :: s.inp = List.replicate m true ++ false :: tl)
    (ho : s.get R.one = 1) :
    Run readNatLoop1 s (fun s' t =>
      s'.inp = tl ∧ s'.get R.cnt = s.get R.cnt + m ∧ s'.get R.ell = s.get R.ell + m ∧
      FrameMem [R.cnt, R.sym, R.ell] s s' ∧ s'.out = s.out ∧ t = 11 * m + 3) := by
  induction m generalizing s b with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at hinp
    obtain ⟨rfl, rfl⟩ := hinp
    unfold readNatLoop1
    rw [Run.while_done (by simpa using hsym)]
    simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hinp
    obtain ⟨rfl, hinp⟩ := hinp
    obtain ⟨b', l', hl⟩ := List.exists_cons_of_ne_nil
      (show List.replicate m true ++ false :: tl ≠ [] by simp)
    have hs : s.inp = b' :: l' := hinp.trans hl
    unfold readNatLoop1
    rw [Run.while_step (by simp [hsym])]
    simp only [hoare, hs, ho]
    refine (ih _ b' (by simp only [hoare]) (by simpa only [hoare] using hl.symm)
      (by simpa only [hoare] using ho)).mono ?_
    rintro s' t ⟨hi, hcnt, hell, hfr, hout, ht⟩
    simp only [hoare] at hcnt hell hfr hout
    refine ⟨hi, ?_, ?_, hfr, hout, ?_⟩
    · rw [hcnt]; push_cast; ring
    · rw [hell]; push_cast; ring
    · omega

/-- The binary loop. `D` are the digits still to read, least significant first; the loop adds
`pw * ofDigits 2 D` to `val`. Costs at most `20 * D.length + 3`. -/
theorem readNatLoop2_spec (D : List ℕ) (rest : List Bool) (s : LState)
    (hinp : s.inp = D.map (fun d => decide (d ≠ 0)) ++ rest) (hD : ∀ d ∈ D, d < 2)
    (hcnt : s.get R.cnt = D.length) (ho : s.get R.one = 1) :
    Run readNatLoop2 s (fun s' t =>
      s'.inp = rest ∧ s'.get R.val = s.get R.val + s.get R.pw * (Nat.ofDigits 2 D : ℕ) ∧
      s'.get R.ell = s.get R.ell + D.length ∧
      FrameMem [R.cnt, R.sym, R.pw, R.val, R.ell] s s' ∧ s'.out = s.out ∧
      t ≤ 20 * D.length + 3) := by
  induction D generalizing s with
  | nil =>
    unfold readNatLoop2
    rw [Run.while_done (by simpa using hcnt)]
    simpa using hinp
  | cons d D ih =>
    have hd : d < 2 := hD d (by simp)
    have hD' : ∀ d ∈ D, d < 2 := fun d' h => hD d' (by simp [h])
    have hs : s.inp = decide (d ≠ 0) :: (D.map (fun d => decide (d ≠ 0)) ++ rest) := by
      rw [hinp]; rfl
    have hcnt' : s.get R.cnt - 1 = D.length := by
      rw [hcnt, List.length_cons]; push_cast; ring
    unfold readNatLoop2
    rw [Run.while_step (by simp [hcnt]; omega)]
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · simp only [hoare, Run.ite_iff, hs, ho, hcnt', decide_false, Bool.false_eq_true]
      refine (ih _ (by simp only [hoare]) hD' (by simp only [hoare])
        (by simpa only [hoare] using ho)).mono ?_
      rintro s' t ⟨hi, hval, hell, hfr, hout, ht⟩
      simp only [hoare] at hval hell hfr hout
      refine ⟨hi, ?_, ?_, hfr, hout, ?_⟩
      · rw [hval, Nat.ofDigits_cons]; push_cast; ring
      · rw [hell, List.length_cons]; push_cast; ring
      · simp only [List.length_cons]; omega
    · simp only [hoare, Run.ite_iff, hs, ho, hcnt', decide_true]
      refine (ih _ (by simp only [hoare]) hD' (by simp only [hoare])
        (by simpa only [hoare] using ho)).mono ?_
      rintro s' t ⟨hi, hval, hell, hfr, hout, ht⟩
      simp only [hoare] at hval hell hfr hout
      refine ⟨hi, ?_, ?_, hfr, hout, ?_⟩
      · rw [hval, Nat.ofDigits_cons]; push_cast; ring
      · rw [hell, List.length_cons]; push_cast; ring
      · simp only [List.length_cons]; omega

/-- `readNat` with its exact cost bound `31 * (number of binary digits) + 17`. -/
theorem readNat_spec_tight (k : ℕ) (rest : List Bool) (s : LState)
    (hinp : s.inp = (encodeNat k).map symBool ++ rest)
    (hz : s.get R.zero = 0) (ho : s.get R.one = 1) :
    Run readNat s (fun s' t =>
      s'.inp = rest ∧ s'.get R.val = k ∧
      s'.get R.ell = s.get R.ell + (encodeNat k).length ∧
      FrameMem [R.cnt, R.sym, R.pw, R.val, R.ell] s s' ∧ s'.out = s.out ∧
      t ≤ 31 * (Nat.digits 2 k).length + 17) := by
  rw [encodeNat_map_symBool, List.append_assoc, List.cons_append] at hinp
  obtain ⟨b, l, hbl⟩ := List.exists_cons_of_ne_nil
    (show List.replicate (Nat.digits 2 k).length true ++
      false :: ((Nat.digits 2 k).map (fun d => decide (d ≠ 0)) ++ rest) ≠ [] by simp)
  have hs : s.inp = b :: l := hinp.trans hbl
  rw [readNat_eq]
  simp only [hoare, hs, hz, ho]
  refine (readNatLoop1_spec (Nat.digits 2 k).length _ _ b (by simp only [hoare])
    (by simpa only [hoare] using hbl.symm) (by simpa only [hoare] using ho)).mono ?_
  rintro s₁ t₁ ⟨hi₁, hcnt₁, hell₁, hfr₁, hout₁, ht₁⟩
  simp only [hoare] at hcnt₁ hell₁ hfr₁ hout₁
  have hz₁ : s₁.get R.zero = 0 := by rw [hfr₁.get_eq (by decide), hz]
  have ho₁ : s₁.get R.one = 1 := by rw [hfr₁.get_eq (by decide), ho]
  refine (readNatLoop2_spec (Nat.digits 2 k) rest _ (by simpa only [hoare] using hi₁)
    (fun d hd => Nat.digits_lt_base (by norm_num) hd)
    (by simpa only [hoare] using hcnt₁) (by simpa only [hoare] using ho₁)).mono ?_
  rintro s₂ t₂ ⟨hi₂, hval₂, hell₂, hfr₂, hout₂, ht₂⟩
  simp only [hoare, hz₁, Nat.ofDigits_digits] at hval₂ hell₂ hfr₂ hout₂
  refine ⟨hi₂, by simpa using hval₂, ?_, hfr₁.trans' hfr₂, hout₂.trans hout₁, by omega⟩
  rw [hell₂, hell₁, encodeNat_length]; push_cast; ring

/-- **`readNat`**: reads one encoded natural number into `val` and counts the symbols in
`ell`. -/
theorem readNat_spec (k : ℕ) (rest : List Bool) (s : LState)
    (hinp : s.inp = (encodeNat k).map symBool ++ rest)
    (hz : s.get R.zero = 0) (ho : s.get R.one = 1) :
    ∃ s' t, Exec procedures readNat s s' t ∧
      s'.inp = rest ∧ s'.get R.val = k ∧
      s'.get R.ell = s.get R.ell + (encodeNat k).length ∧
      (∀ r, r ∉ [R.cnt, R.sym, R.pw, R.val, R.ell] → ∀ i, s'.mem r i = s.mem r i) ∧
      s'.out = s.out ∧
      t ≤ 40 * (encodeNat k).length + 40 := by
  refine (readNat_spec_tight k rest s hinp hz ho).mono ?_
  rintro s' t ⟨hi, hval, hell, hfr, hout, ht⟩
  refine ⟨hi, hval, hell, hfr, hout, ?_⟩
  rw [encodeNat_length]; omega

/-! ## `readInput` -/

/-- Inner loop of `readInput`: the entries of one row. -/
def readRowLoop : Stmt :=
  .while (.nz R.rj)
    (.inp R.sg ;; inc R.ell ;; readNat ;;
     .ite (.nz R.sg) (negate R.val) .skip ;;
     .put R.cols R.p R.val ;;
     .add R.p R.p R.n ;; dec R.rj)

/-- Outer loop of `readInput`: the rows. -/
def readRowsLoop : Stmt :=
  .while (.nz R.ri)
    (.assign R.p R.i ;; .assign R.rj R.n ;; readRowLoop ;; inc R.i ;; dec R.ri)

theorem readInput_eq :
    readInput = (readNat ;; .assign R.n R.val ;; clear R.i ;; .assign R.ri R.n ;; readRowsLoop) :=
  rfl

/-- The row loop: reads the signed entries `vs` and stores entry number `m` at
`cols[p + m * n]`, where `p` is the pointer on entry. Every other cell of `cols` is unchanged.
Costs at most 64 instructions per input symbol, plus 3. -/
theorem readRowLoop_spec (n : ℕ) (hn : 0 < n) (vs : List ℤ) (rest : List Bool) (s : LState)
    (hinp : s.inp = (vs.flatMap encodeInt).map symBool ++ rest)
    (hrj : s.get R.rj = vs.length) (hnn : s.get R.n = n)
    (hz : s.get R.zero = 0) (ho : s.get R.one = 1) :
    Run readRowLoop s (fun s' t =>
      s'.inp = rest ∧
      (∀ (m : ℕ) (hm : m < vs.length), s'.mem R.cols (s.get R.p + m * n) = vs[m]) ∧
      (∀ q, (∀ m : ℕ, m < vs.length → q ≠ s.get R.p + m * n) →
        s'.mem R.cols q = s.mem R.cols q) ∧
      s'.get R.ell = s.get R.ell + (vs.flatMap encodeInt).length ∧
      FrameMem [R.idx, R.cnt, R.sym, R.pw, R.val, R.ell, R.sg, R.p, R.rj, R.cols] s s' ∧
      s'.out = s.out ∧ t ≤ 64 * (vs.flatMap encodeInt).length + 3) := by
  induction vs generalizing s with
  | nil =>
    unfold readRowLoop
    rw [Run.while_done (by simpa using hrj)]
    simpa using hinp
  | cons v vs ih =>
    have hs : s.inp = decide (v < 0) :: ((encodeNat v.natAbs).map symBool ++
        ((vs.flatMap encodeInt).map symBool ++ rest)) := by
      rw [hinp, List.flatMap_cons, List.map_append, encodeInt_map_symBool, List.append_assoc]
      rfl
    have hrj' : s.get R.rj - 1 = vs.length := by
      rw [hrj, List.length_cons]; push_cast; ring
    have hnpos : (0 : ℤ) < n := by exact_mod_cast hn
    unfold readRowLoop
    rw [Run.while_step (by simp [hrj]; omega)]
    simp only [hoare, hs, ho]
    -- the magnitude
    refine Run.mono (readNat_spec v.natAbs ((vs.flatMap encodeInt).map symBool ++ rest) _
      (by simp only [hoare]) (by simpa only [hoare] using hz)
      (by simpa only [hoare] using ho)) ?_
    rintro s₂ t₂ ⟨hi₂, hval₂, hell₂, (hfr₂ : FrameMem _ _ _), hout₂, ht₂⟩
    simp only [hoare] at hell₂ hout₂
    have hfs : FrameMem [R.cnt, R.sym, R.pw, R.val, R.ell, R.sg] s s₂ := by
      simpa only [hoare] using
        (FrameMem.mono (rs := [R.cnt, R.sym, R.pw, R.val, R.ell, R.sg]) hfr₂ (by decide))
    have hsg₂ : s₂.get R.sg = if v < 0 then 1 else 0 := by
      rw [hfr₂.get_eq (by decide)]; simp only [hoare]
    have hz₂ : s₂.get R.zero = 0 := by rw [hfs.get_eq (by decide), hz]
    -- the sign: cut here, so that both branches continue with the same proof
    refine Run.mono (P := fun s₃ t₃ => s₃.get R.val = v ∧ FrameMem [R.val] s₂ s₃ ∧
      s₃.inp = s₂.inp ∧ s₃.out = s₂.out ∧ t₃ ≤ 6) ?_ ?_
    · simp only [hoare, Run.ite_iff, hsg₂, hz₂, hval₂]
      by_cases hv : v < 0
      · simp only [hv, hoare]; omega
      · simp only [hv, hoare]; omega
    rintro s₃ t₃ ⟨hval₃, hfr₃, hi₃, hout₃, ht₃⟩
    have hfs₃ : FrameMem [R.cnt, R.sym, R.pw, R.val, R.ell, R.sg] s s₃ := hfs.trans' hfr₃
    have hp₃ : s₃.get R.p = s.get R.p := hfs₃.get_eq (by decide)
    have hn₃ : s₃.get R.n = n := by rw [hfs₃.get_eq (by decide), hnn]
    have hrj₃ : s₃.get R.rj = s.get R.rj := hfs₃.get_eq (by decide)
    have ho₃ : s₃.get R.one = 1 := by rw [hfs₃.get_eq (by decide), ho]
    have hz₃ : s₃.get R.zero = 0 := by rw [hfs₃.get_eq (by decide), hz]
    have hell₃ : s₃.get R.ell = s₂.get R.ell := hfr₃.get_eq (by decide)
    have hcols₃ : ∀ q, s₃.mem R.cols q = s.mem R.cols q := fun q => hfs₃.mem_eq (by decide) q
    simp only [hp₃, hn₃, hrj₃, ho₃, hval₃, hrj']
    refine (ih _ (by simp only [hoare, hi₃, hi₂]) (by simp only [hoare])
      (by simpa only [hoare] using hn₃) (by simpa only [hoare] using hz₃)
      (by simpa only [hoare] using ho₃)).mono ?_
    rintro s' t ⟨hi', hcol', hunch', hell', hfr', hout', ht'⟩
    simp only [hoare] at hcol' hunch' hell' hfr' hout'
    refine ⟨hi', ?_, ?_, ?_, hfs₃.trans' hfr', ?_, ?_⟩
    · intro m hm
      cases m with
      | zero =>
        have hne : ∀ m : ℕ, m < vs.length → s.get R.p ≠ s.get R.p + n + m * n := by
          intro m _ e
          have : (0 : ℤ) ≤ (m : ℤ) * n := by positivity
          omega
        simpa using hunch' (s.get R.p) hne
      | succ m =>
        have := hcol' m (by simpa using hm)
        simp only [List.getElem_cons_succ]
        rw [← this]; congr 1; push_cast; ring
    · intro q hq
      have h0 : q ≠ s.get R.p := by simpa using hq 0 (by simp)
      rw [hunch' q (fun m hm e => hq (m + 1) (by simpa using hm) (by rw [e]; push_cast; ring)),
        if_neg h0]
      exact hcols₃ q
    · rw [hell', hell₃, hell₂, List.flatMap_cons, List.length_append, encodeInt_length]
      push_cast; ring
    · rw [hout', hout₃, hout₂]
    · simp only [List.flatMap_cons, List.length_append, encodeInt_length]
      omega

/-- For `0 ≤ i < n`, the cell `j * n + i` lies in residue class `i`. -/
theorem mul_add_emod_of_lt (j : ℤ) {i n : ℕ} (h : i < n) : (j * n + i) % (n : ℤ) = i := by
  rw [add_comm, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h)

/-- The rows loop: reads `rows` (each of length `n`) starting with row index `i₀`; entry `j`
of row number `a` goes to `cols[j * n + (i₀ + a)]`. Cells of `cols` in other residue classes
mod `n` are unchanged. Costs at most 72 instructions per input symbol, plus 3. -/
theorem readRowsLoop_spec (n : ℕ) (hn : 0 < n) (rows : List (List ℤ)) (rest : List Bool)
    (s : LState) (i₀ : ℕ) (hrows : ∀ row ∈ rows, row.length = n)
    (hinp : s.inp = (rows.flatMap (fun row => row.flatMap encodeInt)).map symBool ++ rest)
    (hri : s.get R.ri = rows.length) (hi : s.get R.i = i₀) (hbound : i₀ + rows.length ≤ n)
    (hnn : s.get R.n = n) (hz : s.get R.zero = 0) (ho : s.get R.one = 1) :
    Run readRowsLoop s (fun s' t =>
      s'.inp = rest ∧
      (∀ (a : ℕ) (ha : a < rows.length) (j : ℕ) (hj : j < rows[a].length),
        s'.mem R.cols ((j : ℤ) * n + ((i₀ : ℤ) + a)) = rows[a][j]) ∧
      (∀ q : ℤ, ¬ ((i₀ : ℤ) ≤ q % n ∧ q % n < (i₀ : ℤ) + rows.length) →
        s'.mem R.cols q = s.mem R.cols q) ∧
      s'.get R.ell = s.get R.ell + (rows.flatMap (fun row => row.flatMap encodeInt)).length ∧
      FrameMem [R.idx, R.cnt, R.sym, R.pw, R.val, R.ell, R.sg, R.i, R.p, R.ri, R.rj, R.cols]
        s s' ∧
      s'.out = s.out ∧
      t ≤ 72 * (rows.flatMap (fun row => row.flatMap encodeInt)).length + 3) := by
  induction rows generalizing s i₀ with
  | nil =>
    unfold readRowsLoop
    rw [Run.while_done (by simpa using hri)]
    simpa using hinp
  | cons row rows ih =>
    have hrow : row.length = n := hrows row (by simp)
    have hrows' : ∀ r ∈ rows, r.length = n := fun r h => hrows r (by simp [h])
    have hs : s.inp = (row.flatMap encodeInt).map symBool ++
        ((rows.flatMap (fun row => row.flatMap encodeInt)).map symBool ++ rest) := by
      rw [hinp, List.flatMap_cons, List.map_append, List.append_assoc]
    have hri' : s.get R.ri - 1 = rows.length := by
      rw [hri, List.length_cons]; push_cast; ring
    have hlen := two_mul_length_le_flatMap_encodeInt row
    have hi₀ : i₀ < n := by simp only [List.length_cons] at hbound; omega
    unfold readRowsLoop
    rw [Run.while_step (by simp [hri]; omega)]
    simp only [hoare, hi, hnn]
    refine Run.mono (readRowLoop_spec n hn row _ _ (by simpa only [hoare] using hs)
      (by simp only [hoare, hrow]) (by simpa only [hoare] using hnn)
      (by simpa only [hoare] using hz) (by simpa only [hoare] using ho)) ?_
    rintro s₂ t₂ ⟨hi₂, hcol₂, hunch₂, hell₂, hfr₂, hout₂, ht₂⟩
    simp only [hoare] at hcol₂ hunch₂ hell₂ hfr₂ hout₂
    have hi₂' : s₂.get R.i = i₀ := by rw [hfr₂.get_eq (by decide), hi]
    have hri₂ : s₂.get R.ri = s.get R.ri := hfr₂.get_eq (by decide)
    have ho₂ : s₂.get R.one = 1 := by rw [hfr₂.get_eq (by decide), ho]
    have hz₂ : s₂.get R.zero = 0 := by rw [hfr₂.get_eq (by decide), hz]
    have hn₂ : s₂.get R.n = n := by rw [hfr₂.get_eq (by decide), hnn]
    simp only [hoare, hi₂', hri₂, ho₂, hri']
    refine (ih _ (i₀ + 1) hrows' (by simpa only [hoare] using hi₂) (by simp only [hoare])
      (by simp only [hoare]; push_cast; ring)
      (by simp only [List.length_cons] at hbound; omega)
      (by simpa only [hoare] using hn₂) (by simpa only [hoare] using hz₂)
      (by simpa only [hoare] using ho₂)).mono ?_
    rintro s' t ⟨hi', hcol', hunch', hell', hfr', hout', ht'⟩
    simp only [hoare] at hcol' hunch' hell' hfr' hout'
    refine ⟨hi', ?_, ?_, ?_, hfr₂.trans' hfr', ?_, ?_⟩
    · intro a ha j hj
      cases a with
      | zero =>
        simp only [List.getElem_cons_zero] at hj ⊢
        have hq : ((j : ℤ) * n + i₀) % (n : ℤ) = i₀ := mul_add_emod_of_lt j hi₀
        have := hunch' ((j : ℤ) * n + i₀) (by rw [hq]; push_cast; omega)
        simp only [Nat.cast_zero, add_zero]
        rw [this, add_comm]
        exact hcol₂ j hj
      | succ a =>
        have := hcol' a (by simpa using ha) j (by simpa using hj)
        simp only [List.getElem_cons_succ]
        rw [← this]; congr 1; push_cast; ring
    · intro q hq
      simp only [List.length_cons] at hq
      push_cast at hq hunch'
      rw [hunch' q (by omega)]
      refine hunch₂ q (fun m _ e => hq ?_)
      have : q % (n : ℤ) = i₀ := by rw [e, add_comm]; exact mul_add_emod_of_lt m hi₀
      omega
    · rw [hell', hell₂, List.flatMap_cons, List.length_append]
      push_cast; ring
    · rw [hout', hout₂]
    · simp only [List.flatMap_cons, List.length_append]
      omega

/-- **`readInput`**: reads the dimension and the matrix; entry `(i, j)` ends up in
`cols[j * n + i]`. -/
theorem readInput_spec {n : ℕ} (hn : 0 < n) (B : HermiteSVP.Basis n) (s : LState)
    (hinp : s.inp = (HermiteSVP.encodeInput B).map symBool)
    (hz : s.get R.zero = 0) (ho : s.get R.one = 1) (hell : s.get R.ell = 0) :
    ∃ s' t, Exec procedures readInput s s' t ∧
      s'.inp = [] ∧ s'.get R.n = n ∧
      s'.get R.ell = (HermiteSVP.encodeInput B).length ∧
      (∀ i j : Fin n, s'.mem R.cols ((j : ℤ) * n + i) = B i j) ∧
      (∀ r, r ∉ [R.idx, R.cnt, R.sym, R.pw, R.val, R.ell, R.sg, R.i, R.p, R.ri, R.rj, R.n,
          R.cols] → ∀ i, s'.mem r i = s.mem r i) ∧
      s'.out = s.out ∧
      t ≤ 100 * (HermiteSVP.encodeInput B).length + 100 := by
  change Run _ _ _
  -- the matrix as a list of rows
  obtain ⟨rows, hrows⟩ : ∃ rows : List (List ℤ),
      rows = (List.finRange n).map (fun i => (List.finRange n).map (fun j => B i j)) := ⟨_, rfl⟩
  have hlen : rows.length = n := by simp [hrows]
  have hrowlen : ∀ row ∈ rows, row.length = n := by
    intro row hrow
    rw [hrows, List.mem_map] at hrow
    obtain ⟨i, -, rfl⟩ := hrow
    simp
  have henc : encodeInput B = encodeNat n ++ rows.flatMap (fun row => row.flatMap encodeInt) := by
    simp [encodeInput, hrows, List.flatMap_map]
  have hs : s.inp = (encodeNat n).map symBool ++
      ((rows.flatMap (fun row => row.flatMap encodeInt)).map symBool ++ []) := by
    rw [hinp, henc, List.map_append, List.append_nil]
  rw [readInput_eq]
  simp only [hoare]
  refine Run.mono (readNat_spec n _ s hs hz ho) ?_
  rintro s₁ t₁ ⟨hi₁, hval₁, hell₁, (hfr₁ : FrameMem _ _ _), hout₁, ht₁⟩
  have hz₁ : s₁.get R.zero = 0 := by rw [hfr₁.get_eq (by decide), hz]
  have ho₁ : s₁.get R.one = 1 := by rw [hfr₁.get_eq (by decide), ho]
  simp only [hval₁, hz₁]
  refine (readRowsLoop_spec n hn rows [] _ 0 hrowlen (by simpa only [hoare] using hi₁)
    (by simp only [hoare, hlen]) (by simp only [hoare]; rfl) (by omega) (by simp only [hoare])
    (by simpa only [hoare] using hz₁) (by simpa only [hoare] using ho₁)).mono ?_
  rintro s' t ⟨hi', hcol', -, hell', hfr', hout', ht'⟩
  simp only [hoare] at hell' hout'
  have hfr'' : FrameMem [R.idx, R.cnt, R.sym, R.pw, R.val, R.ell, R.sg, R.i, R.p, R.ri, R.rj,
      R.n, R.cols] s₁ s' := by
    simpa only [hoare] using (FrameMem.mono (rs := [R.idx, R.cnt, R.sym, R.pw, R.val, R.ell,
      R.sg, R.i, R.p, R.ri, R.rj, R.n, R.cols]) hfr' (by decide))
  refine ⟨hi', ?_, ?_, ?_, hfr₁.trans' hfr'', by rw [hout', hout₁], ?_⟩
  · rw [hfr'.get_eq (by decide)]; simp only [hoare]
  · rw [hell', hell₁, hell, henc, List.length_append]; push_cast; ring
  · intro i j
    have := hcol' i (by rw [hlen]; exact i.2) j (by rw [hrowlen _ (List.getElem_mem _)]; exact j.2)
    simp only [Nat.cast_zero, zero_add] at this
    rw [this]
    simp [hrows]
  · rw [henc, List.length_append]
    omega

-- #print axioms mulS_spec
-- #print axioms readNat_spec
-- #print axioms readInput_spec

end HermiteSVP.Candidate
