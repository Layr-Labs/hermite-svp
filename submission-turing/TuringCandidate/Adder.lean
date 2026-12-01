import TuringCandidate.StepTape1

/-!
# The adder automaton and `normalize`

* `sval`: the value of a two's-complement digit string (least significant digit first,
  sign symbol last); `sval (canon z) = z`, sign extension keeps the value, and a string
  without a redundant leading digit is `canon` of its value.
* `Mc.run_both`, `Mc.run_P2a`, `Mc.run_P2b`: runs of the adder automaton from each kind
  of control state, with the arithmetic invariant
  `value written = value of the two remaining tails + carry`.
* `Mc.exec_trimWhile`: the loop of `trimLoop`.
* `Mc.exec_addNorm`: `adder neg ;; normalize` on an accumulator layout.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-! ## Values of digit strings -/

/-- Value of a list of bits read as an infinite two's-complement expansion in which the
last bit is repeated forever; `last` is the bit preceding the list (so the empty list
denotes `-last`). -/
def ev (last : ℕ) : List ℕ → ℤ
  | [] => -(last : ℤ)
  | d :: l => d + 2 * ev d l

@[simp] theorem ev_nil (last : ℕ) : ev last [] = -(last : ℤ) := rfl
@[simp] theorem ev_cons (last d : ℕ) (l : List ℕ) : ev last (d :: l) = d + 2 * ev d l := rfl

theorem ev_of_ne_nil {l : List ℕ} (h : l ≠ []) (a b : ℕ) : ev a l = ev b l := by
  cases l with
  | nil => exact absurd rfl h
  | cons d l => rfl

/-- The last bit of a list preceded by the bit `a`. -/
def lastBit (a : ℕ) : List ℕ → ℕ
  | [] => a
  | d :: l => lastBit d l

/-- Repeating the last bit does not change the value. -/
theorem ev_append_last (l : List ℕ) (a : ℕ) : ev a (l ++ [lastBit a l]) = ev a l := by
  induction l generalizing a with
  | nil => simp [lastBit]; ring
  | cons d l ih =>
    rw [show lastBit a (d :: l) = lastBit d l from rfl, List.cons_append, ev_cons, ih, ev_cons]

/-- Complementing every bit maps the value `v` to `-1 - v`. -/
theorem ev_compl (g : Symbol → ℕ) (hg : ∀ x, g x ≤ 1) (l : List Symbol) (a : ℕ) (ha : a ≤ 1) :
    ev (1 - a) (l.map fun x => 1 - g x) = -1 - ev a (l.map g) := by
  induction l generalizing a with
  | nil => simp; omega
  | cons d l ih =>
    have := hg d
    simp only [List.map_cons, ev_cons, ih (g d) (hg d)]
    omega

/-- A symbol is a binary digit. -/
def Dig (l : List Symbol) : Prop := ∀ x ∈ l, x = Symbol.zero ∨ x = Symbol.one

theorem Dig.ne_blank {l : List Symbol} (h : Dig l) : ∀ x ∈ l, x ≠ Symbol.blank := by
  intro x hx; rcases h x hx with rfl | rfl <;> simp

theorem Dig.of_no_blank {l : List Symbol} (h : ∀ x ∈ l, x ≠ Symbol.blank) : Dig l := by
  intro x hx; have := h x hx; cases x <;> simp_all

theorem Dig.cons {d : Symbol} {l : List Symbol} (hd : d = Symbol.zero ∨ d = Symbol.one)
    (h : Dig l) : Dig (d :: l) := by
  intro x hx; rcases List.mem_cons.1 hx with rfl | hx
  · exact hd
  · exact h x hx

theorem Dig.tail {d : Symbol} {l : List Symbol} (h : Dig (d :: l)) : Dig l :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Dig.head {d : Symbol} {l : List Symbol} (h : Dig (d :: l)) :
    d = Symbol.zero ∨ d = Symbol.one := h d (List.mem_cons_self ..)

theorem dig_canon (z : ℤ) : Dig (canon z) := Dig.of_no_blank (canon_no_blank z)

theorem Mc.bitOf_le (x : Symbol) : Mc.bitOf x ≤ 1 := by
  unfold Mc.bitOf; split_ifs <;> omega

@[simp] theorem Mc.bitOf_zero : Mc.bitOf .zero = 0 := rfl
@[simp] theorem Mc.bitOf_one : Mc.bitOf .one = 1 := rfl

theorem Mc.bitOf_symOfBit (n : ℕ) : Mc.bitOf (Mc.symOfBit n) = n % 2 := by
  unfold Mc.bitOf Mc.symOfBit; split_ifs <;> simp_all

theorem Mc.symOfBit_dig (n : ℕ) : Mc.symOfBit n = Symbol.zero ∨ Mc.symOfBit n = Symbol.one := by
  unfold Mc.symOfBit; split_ifs <;> simp

/-- The integer denoted by a digit string `d₀ … d_{m-1} s`: `Σ dᵢ 2^i - s 2^m`. -/
def sval (l : List Symbol) : ℤ := ev 0 (l.map Mc.bitOf)

theorem sval_singleton (s : Symbol) : sval [s] = -(Mc.bitOf s : ℤ) := by
  simp [sval]; ring

theorem sval_cons {l : List Symbol} (h : l ≠ []) (d : Symbol) :
    sval (d :: l) = Mc.bitOf d + 2 * sval l := by
  simp only [sval, List.map_cons, ev_cons]
  rw [ev_of_ne_nil (by simpa using h) (Mc.bitOf d) 0]

theorem lastBit_map_bitOf (l : List Symbol) (a : ℕ) (h : l ≠ []) :
    lastBit a (l.map Mc.bitOf) = Mc.bitOf (l.getLast h) := by
  induction l generalizing a with
  | nil => exact absurd rfl h
  | cons d l ih =>
    by_cases hl : l = []
    · subst hl; rfl
    · rw [List.getLast_cons hl, ← ih (Mc.bitOf d) hl]; rfl

/-- Sign extension: repeating the sign symbol does not change the value. -/
theorem sval_append_sign {l : List Symbol} (h : l ≠ []) (s : Symbol) (hs : l.getLast h = s) :
    sval (l ++ [s]) = sval l := by
  have h1 : lastBit 0 (l.map Mc.bitOf) = Mc.bitOf s := by
    rw [← hs]; exact lastBit_map_bitOf l 0 h
  have := ev_append_last (l.map Mc.bitOf) 0
  rw [h1] at this
  simpa [sval] using this

theorem sval_canon (z : ℤ) : sval (canon z) = z := by
  induction z using canon_induction with
  | h0 => simp [sval_singleton]
  | h1 => simp [sval_singleton]
  | hs z h0 h1 ih =>
    rw [canon_of_ne h0 h1, sval_cons (canon_ne_nil _), ih]
    split_ifs with h <;> simp <;> omega

/-- A digit string whose digit next to the sign differs from the sign is canonical. -/
theorem canon_sval_snoc (l : List Symbol) (s : Symbol) (hl : Dig l)
    (hs : s = Symbol.zero ∨ s = Symbol.one) (hne : l.getLast? ≠ some s) :
    canon (sval (l ++ [s])) = l ++ [s] := by
  induction l with
  | nil =>
    rcases hs with rfl | rfl <;> simp [sval_singleton]
  | cons d l ih =>
    have hne' : l.getLast? ≠ some s ∨ l = [] := by
      cases l with
      | nil => exact Or.inr rfl
      | cons e l => left; simpa using hne
    have ih' : canon (sval (l ++ [s])) = l ++ [s] := by
      rcases hne' with h | rfl
      · exact ih hl.tail h
      · rcases hs with rfl | rfl <;> simp [sval_singleton]
    have hv : sval ((d :: l) ++ [s]) = Mc.bitOf d + 2 * sval (l ++ [s]) := by
      rw [List.cons_append, sval_cons (by simp)]
    have hd := hl.head
    have hbd := Mc.bitOf_le d
    have h0 : sval ((d :: l) ++ [s]) ≠ 0 := by
      intro h
      have hz : sval (l ++ [s]) = 0 := by omega
      have hb : Mc.bitOf d = 0 := by omega
      rw [hz, canon_zero] at ih'
      have hl' : l = [] := by
        cases l with
        | nil => rfl
        | cons e l => simp at ih'
      subst hl'
      have hs' : s = .zero := by simpa using ih'.symm
      have hd' : d = .zero := by
        rcases hd with rfl | rfl
        · rfl
        · simp at hb
      subst hs'; subst hd'
      simp at hne
    have h1 : sval ((d :: l) ++ [s]) ≠ -1 := by
      intro h
      have hz : sval (l ++ [s]) = -1 := by omega
      have hb : Mc.bitOf d = 1 := by omega
      rw [hz, canon_neg_one] at ih'
      have hl' : l = [] := by
        cases l with
        | nil => rfl
        | cons e l => simp at ih'
      subst hl'
      have hs' : s = .one := by simpa using ih'.symm
      have hd' : d = .one := by
        rcases hd with rfl | rfl
        · simp at hb
        · rfl
      subst hs'; subst hd'
      simp at hne
    rw [canon_of_ne h0 h1, hv]
    have e1 : ((Mc.bitOf d : ℤ) + 2 * sval (l ++ [s])) / 2 = sval (l ++ [s]) := by omega
    rw [e1, ih', List.cons_append]
    congr 1
    rcases hd with rfl | rfl <;> simp

/-! ## The adder automaton -/

/-- The action of every adder transition: write `d` on tape 1, move tapes 1 and 2. -/
theorem Tapes.apply_adAct (τ : Tapes) (d : Symbol) (m1 m2 : Move) :
    τ.apply ⟨τ.scan.a, d, τ.scan.c, .stay, m1, m2⟩ =
      ((τ.write 1 d).moveBy 1 m1.offset).moveBy 2 m2.offset := by
  apply Tapes.ext
  · funext k; fin_cases k <;> simp [Tapes.apply, Act.move]
  · funext k p
    fin_cases k <;> simp [Tapes.apply, Act.write, Function.update_apply] <;>
      intro e <;> rw [e]

namespace Mc

/-- The digit of the tape-2 operand as the adder uses it (complemented when subtracting). -/
def adBv (neg : Bool) (x : Symbol) : ℕ := if neg then 1 - bitOf x else bitOf x

theorem adBv_le (neg : Bool) (x : Symbol) : adBv neg x ≤ 1 := by
  have := bitOf_le x; unfold adBv; split_ifs <;> omega

/-- Transition in the initial state and in the states `adP1 c la lb`. -/
def adBoth (neg : Bool) (s : Sym3) (c la lb : ℕ) : Act × Option ℕ :=
  if s.b ≠ .blank ∧ s.c ≠ .blank then
    (⟨s.a, symOfBit (bitOf s.b + adBv neg s.c + c), s.c, .stay, .left, .right⟩,
      some (adP1 ((bitOf s.b + adBv neg s.c + c) / 2) (bitOf s.b) (adBv neg s.c)))
  else if s.b ≠ .blank then
    (⟨s.a, symOfBit (bitOf s.b + lb + c), s.c, .stay, .left, .stay⟩,
      some (adP2a ((bitOf s.b + lb + c) / 2) lb (bitOf s.b)))
  else if s.c ≠ .blank then
    (⟨s.a, symOfBit (la + adBv neg s.c + c), s.c, .stay, .left, .right⟩,
      some (adP2b ((la + adBv neg s.c + c) / 2) la (adBv neg s.c)))
  else (⟨s.a, symOfBit (la + lb + c), s.c, .stay, .stay, .stay⟩, none)

/-- Transition in the states `adP2a c sb la`. -/
def adA (s : Sym3) (c sb la : ℕ) : Act × Option ℕ :=
  if s.b ≠ .blank then
    (⟨s.a, symOfBit (bitOf s.b + sb + c), s.c, .stay, .left, .stay⟩,
      some (adP2a ((bitOf s.b + sb + c) / 2) sb (bitOf s.b)))
  else (⟨s.a, symOfBit (la + sb + c), s.c, .stay, .stay, .stay⟩, none)

/-- Transition in the states `adP2b c sa lb`. -/
def adB (neg : Bool) (s : Sym3) (c sa lb : ℕ) : Act × Option ℕ :=
  if s.c ≠ .blank then
    (⟨s.a, symOfBit (sa + adBv neg s.c + c), s.c, .stay, .left, .right⟩,
      some (adP2b ((sa + adBv neg s.c + c) / 2) sa (adBv neg s.c)))
  else (⟨s.a, symOfBit (sa + lb + c), s.c, .stay, .stay, .stay⟩, none)

theorem adderStep_zero (neg : Bool) (s : Sym3) :
    adderStep neg 0 s = adBoth neg s (if neg then 1 else 0) 0 0 := rfl

theorem adderStep_P1 (neg : Bool) (s : Sym3) {c la lb : ℕ} (hc : c ≤ 1) (hla : la ≤ 1)
    (hlb : lb ≤ 1) : adderStep neg (adP1 c la lb) s = adBoth neg s c la lb := by
  interval_cases c <;> interval_cases la <;> interval_cases lb <;> rfl

theorem adderStep_P2a (neg : Bool) (s : Sym3) {c sb la : ℕ} (hc : c ≤ 1) (hsb : sb ≤ 1)
    (hla : la ≤ 1) : adderStep neg (adP2a c sb la) s = adA s c sb la := by
  interval_cases c <;> interval_cases sb <;> interval_cases la <;> rfl

theorem adderStep_P2b (neg : Bool) (s : Sym3) {c sa lb : ℕ} (hc : c ≤ 1) (hsa : sa ≤ 1)
    (hlb : lb ≤ 1) : adderStep neg (adP2b c sa lb) s = adB neg s c sa lb := by
  interval_cases c <;> interval_cases sa <;> interval_cases lb <;> rfl

theorem adP1_lt {c la lb : ℕ} (hc : c ≤ 1) (hla : la ≤ 1) (hlb : lb ≤ 1) : adP1 c la lb < 25 := by
  unfold adP1; omega
theorem adP2a_lt {c sb la : ℕ} (hc : c ≤ 1) (hsb : sb ≤ 1) (hla : la ≤ 1) :
    adP2a c sb la < 25 := by
  unfold adP2a; omega
theorem adP2b_lt {c sa lb : ℕ} (hc : c ≤ 1) (hsa : sa ≤ 1) (hlb : lb ≤ 1) :
    adP2b c sa lb < 25 := by
  unfold adP2b; omega

theorem adRun_congr {k : ℕ} {δ : ℕ → Sym3 → Act × Option ℕ} {q : ℕ} {τ τ' : Tapes} {t t' : ℕ}
    (h : AutoRun k δ q τ τ' t) (ht : t = t') : AutoRun k δ q τ τ' t' := ht ▸ h

theorem adRun_step {neg : Bool} {q q' : ℕ} {τ τ' : Tapes} {t : ℕ} {d : Symbol} {m2 : Move}
    (hq : q < 25)
    (h : adderStep neg q τ.scan = (⟨τ.scan.a, d, τ.scan.c, .stay, .left, m2⟩, some q'))
    (hrun : AutoRun 25 (adderStep neg) q'
      (((τ.write 1 d).moveBy 1 (-1)).moveBy 2 m2.offset) τ' t) :
    AutoRun 25 (adderStep neg) q τ τ' (t + 1) := by
  refine AutoRun.step hq (q' := q') (by rw [h]) ?_
  rw [h, Tapes.apply_adAct]; exact hrun

theorem adRun_exit {neg : Bool} {q : ℕ} {τ : Tapes} {d : Symbol} (hq : q < 25)
    (h : adderStep neg q τ.scan = (⟨τ.scan.a, d, τ.scan.c, .stay, .stay, .stay⟩, none)) :
    AutoRun 25 (adderStep neg) q τ (τ.write 1 d) 1 := by
  have := AutoRun.exit (k := 25) (δ := adderStep neg) (τ := τ) hq (by rw [h])
  rw [h, Tapes.apply_adAct] at this
  simpa using this

/-- Outcome of an adder run started with tape 1 on cell `h1`: a digit string `r` of
`n + 1` symbols with value `v` now occupies cells `h1, h1 - 1, …, h1 - n` of tape 1,
whose head is on the last of them; tape 2 moved `d2` cells; nothing else changed. -/
def AdderPost (τ τ' : Tapes) (h1 : ℤ) (n : ℕ) (d2 : ℤ) (v : ℤ) : Prop :=
  ∃ r : List Symbol, r.length = n + 1 ∧ Dig r ∧ sval r = v ∧ SegL (τ'.tapes 1) h1 r ∧
    (∀ p : ℤ, h1 < p ∨ p < h1 - n → τ'.tapes 1 p = τ.tapes 1 p) ∧
    τ'.heads 1 = h1 - n ∧ τ'.heads 2 = τ.heads 2 + d2 ∧ τ'.tapes 2 = τ.tapes 2 ∧
    τ'.heads 0 = τ.heads 0 ∧ τ'.tapes 0 = τ.tapes 0

theorem AdderPost.congr {τ τ' : Tapes} {h1 : ℤ} {n n' : ℕ} {d2 d2' v v' : ℤ}
    (h : AdderPost τ τ' h1 n d2 v) (hn : n = n') (hd : d2 = d2') (hv : v = v') :
    AdderPost τ τ' h1 n' d2' v' := by
  subst hn; subst hd; subst hv; exact h

theorem AdderPost.exit {τ : Tapes} {h1 : ℤ} {d : Symbol} (hh : τ.heads 1 = h1)
    (hd : d = .zero ∨ d = .one) : AdderPost τ (τ.write 1 d) h1 0 0 (-(bitOf d : ℤ)) := by
  refine ⟨[d], rfl, ?_, sval_singleton d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_singleton] at hx; subst hx; exact hd
  · intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0; simp [hh]
  · intro p hp
    simp only [Tapes.write_tapes, Function.update_self, hh]
    exact Function.update_of_ne (by omega) _ _
  · simp [hh]
  · simp
  · simp
  · simp
  · simp

theorem AdderPost.step {τ τ' : Tapes} {h1 : ℤ} {d : Symbol} {n : ℕ} {d2 v : ℤ} (m2 : Move)
    (hh : τ.heads 1 = h1) (hd : d = .zero ∨ d = .one)
    (hp : AdderPost (((τ.write 1 d).moveBy 1 (-1)).moveBy 2 m2.offset) τ' (h1 - 1) n d2 v) :
    AdderPost τ τ' h1 (n + 1) (m2.offset + d2) (bitOf d + 2 * v) := by
  obtain ⟨r, hlen, hdig, hval, hseg, hfr, hh1, hh2, ht2, hh0, ht0⟩ := hp
  have hne : r ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  refine ⟨d :: r, by simp [hlen], Dig.cons hd hdig, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sval_cons hne, hval]
  · rw [segL_cons]; refine ⟨?_, hseg⟩
    rw [hfr h1 (Or.inl (by omega))]; simp [hh]
  · intro p hp
    rw [hfr p (by push_cast at hp; omega)]
    simp only [Tapes.moveBy_tapes, Tapes.write_tapes, Function.update_self, hh]
    exact Function.update_of_ne (by omega) _ _
  · rw [hh1]; push_cast; ring
  · rw [hh2]; simp; ring
  · rw [ht2]; simp
  · rw [hh0]; simp
  · rw [ht0]; simp

/-- The carry is the one produced by the last two digits read. -/
def AdCons (c la lb : ℕ) : Prop := c ≤ la + lb ∧ la + lb ≤ c + 1

theorem adCons_next {a b c : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    AdCons ((a + b + c) / 2) a b := by
  unfold AdCons; omega

/-- Value of the sign symbol written when both strings are exhausted. -/
theorem adSign_val {c la lb : ℕ} (h : AdCons c la lb) :
    -(bitOf (symOfBit (la + lb + c)) : ℤ) = -(la : ℤ) + -(lb : ℤ) + c := by
  rw [bitOf_symOfBit]; unfold AdCons at h; omega

/-- Runs from `adP2a c sb la`: the tape-2 operand is exhausted, its sign bit is `sb`. -/
theorem run_P2a (neg : Bool) : ∀ (x : List Symbol) (τ : Tapes) (c sb la : ℕ) (h1 : ℤ),
    c ≤ 1 → sb ≤ 1 → la ≤ 1 → (x = [] → AdCons c la sb) →
    τ.heads 1 = h1 → SegL (τ.tapes 1) h1 x → Dig x → τ.tapes 1 (h1 - x.length) = .blank →
    ∃ τ', AutoRun 25 (adderStep neg) (adP2a c sb la) τ τ' (x.length + 1) ∧
      AdderPost τ τ' h1 x.length 0 (ev la (x.map bitOf) + -(sb : ℤ) + c)
  | [], τ, c, sb, la, h1, hc, hsb, hla, hcons, hh, _, _, hbl => by
    have hb : τ.scan.b = .blank := by simpa [hh] using hbl
    have hstep : adderStep neg (adP2a c sb la) τ.scan =
        (⟨τ.scan.a, symOfBit (la + sb + c), τ.scan.c, .stay, .stay, .stay⟩, none) := by
      rw [adderStep_P2a neg _ hc hsb hla, adA, if_neg (by rw [hb]; simp)]
    exact ⟨_, adRun_exit (adP2a_lt hc hsb hla) hstep,
      (AdderPost.exit hh (symOfBit_dig _)).congr rfl rfl
        (by rw [adSign_val (hcons rfl)]; simp)⟩
  | s :: x, τ, c, sb, la, h1, hc, hsb, hla, _, hh, hseg, hdig, hbl => by
    obtain ⟨hs0, hseg'⟩ := segL_cons.1 hseg
    have hsd := hdig.head
    have hb : τ.scan.b = s := by simp [hh, hs0]
    have hsnb : s ≠ .blank := by rcases hsd with rfl | rfl <;> simp
    have hs1 := bitOf_le s
    have hstep : adderStep neg (adP2a c sb la) τ.scan =
        (⟨τ.scan.a, symOfBit (bitOf s + sb + c), τ.scan.c, .stay, .left, .stay⟩,
          some (adP2a ((bitOf s + sb + c) / 2) sb (bitOf s))) := by
      rw [adderStep_P2a neg _ hc hsb hla, adA, hb, if_pos hsnb]
    have hbl' : τ.tapes 1 (h1 - 1 - x.length) = .blank := by
      rw [← hbl]; congr 1; simp; ring
    obtain ⟨τ', hrun, hpost⟩ := run_P2a neg x
      (((τ.write 1 (symOfBit (bitOf s + sb + c))).moveBy 1 (-1)).moveBy 2 Move.stay.offset)
      ((bitOf s + sb + c) / 2) sb (bitOf s) (h1 - 1) (by omega) hsb hs1
      (fun _ => adCons_next hs1 hsb hc) (by simp [hh]; ring)
      (by
        simp only [Tapes.moveBy_tapes, Tapes.write_tapes, Function.update_self, hh]
        exact hseg'.congr fun p hp _ => Function.update_of_ne (by omega) _ _)
      hdig.tail
      (by
        simp only [Tapes.moveBy_tapes, Tapes.write_tapes, Function.update_self, hh]
        rw [Function.update_of_ne (by omega)]; exact hbl')
    refine ⟨τ', adRun_step (adP2a_lt hc hsb hla) hstep hrun, ?_⟩
    refine (AdderPost.step Move.stay hh (symOfBit_dig _) hpost).congr rfl (by simp) ?_
    rw [bitOf_symOfBit]; simp only [List.map_cons, ev_cons]; push_cast; omega

/-- Runs from `adP2b c sa lb`: the accumulator is exhausted, its sign bit is `sa`. -/
theorem run_P2b (neg : Bool) : ∀ (y : List Symbol) (τ : Tapes) (c sa lb : ℕ) (h1 h2 : ℤ),
    c ≤ 1 → sa ≤ 1 → lb ≤ 1 → (y = [] → AdCons c sa lb) →
    τ.heads 1 = h1 → τ.heads 2 = h2 → Seg (τ.tapes 2) h2 y → Dig y →
    τ.tapes 2 (h2 + y.length) = .blank →
    ∃ τ', AutoRun 25 (adderStep neg) (adP2b c sa lb) τ τ' (y.length + 1) ∧
      AdderPost τ τ' h1 y.length y.length (-(sa : ℤ) + ev lb (y.map (adBv neg)) + c)
  | [], τ, c, sa, lb, h1, h2, hc, hsa, hlb, hcons, hh, hh2, _, _, hbl => by
    have hb : τ.scan.c = .blank := by simpa [hh2] using hbl
    have hstep : adderStep neg (adP2b c sa lb) τ.scan =
        (⟨τ.scan.a, symOfBit (sa + lb + c), τ.scan.c, .stay, .stay, .stay⟩, none) := by
      rw [adderStep_P2b neg _ hc hsa hlb, adB, if_neg (by rw [hb]; simp)]
    exact ⟨_, adRun_exit (adP2b_lt hc hsa hlb) hstep,
      (AdderPost.exit hh (symOfBit_dig _)).congr rfl (by simp)
        (by rw [adSign_val (hcons rfl)]; simp)⟩
  | u :: y, τ, c, sa, lb, h1, h2, hc, hsa, hlb, _, hh, hh2, hseg, hdig, hbl => by
    obtain ⟨hu0, hseg'⟩ := seg_cons.1 hseg
    have hud := hdig.head
    have hb : τ.scan.c = u := by simp [hh2, hu0]
    have hunb : u ≠ .blank := by rcases hud with rfl | rfl <;> simp
    have hu1 := adBv_le neg u
    have hstep : adderStep neg (adP2b c sa lb) τ.scan =
        (⟨τ.scan.a, symOfBit (sa + adBv neg u + c), τ.scan.c, .stay, .left, .right⟩,
          some (adP2b ((sa + adBv neg u + c) / 2) sa (adBv neg u))) := by
      rw [adderStep_P2b neg _ hc hsa hlb, adB, hb, if_pos hunb]
    have hbl' : τ.tapes 2 (h2 + 1 + y.length) = .blank := by
      rw [← hbl]; congr 1; simp; ring
    obtain ⟨τ', hrun, hpost⟩ := run_P2b neg y
      (((τ.write 1 (symOfBit (sa + adBv neg u + c))).moveBy 1 (-1)).moveBy 2 Move.right.offset)
      ((sa + adBv neg u + c) / 2) sa (adBv neg u) (h1 - 1) (h2 + 1) (by omega) hsa hu1
      (fun _ => adCons_next hsa hu1 hc) (by simp [hh]; ring) (by simp [hh2])
      (by simpa using hseg') hdig.tail (by simpa using hbl')
    refine ⟨τ', adRun_step (adP2b_lt hc hsa hlb) hstep hrun, ?_⟩
    refine (AdderPost.step Move.right hh (symOfBit_dig _) hpost).congr rfl
      (by simp; ring) ?_
    rw [bitOf_symOfBit]; simp only [List.map_cons, ev_cons]; push_cast; omega

/-- Runs from the initial state or a state `adP1 c la lb` (any state `q` whose
transition is `adBoth · c la lb`): `x` is the rest of the accumulator, `y` the rest of
the tape-2 operand. -/
theorem run_both (neg : Bool) : ∀ (x y : List Symbol) (τ : Tapes) (q c la lb : ℕ) (h1 h2 : ℤ),
    q < 25 → (∀ s, adderStep neg q s = adBoth neg s c la lb) →
    c ≤ 1 → la ≤ 1 → lb ≤ 1 → (x = [] → y = [] → AdCons c la lb) →
    τ.heads 1 = h1 → SegL (τ.tapes 1) h1 x → Dig x → τ.tapes 1 (h1 - x.length) = .blank →
    τ.heads 2 = h2 → Seg (τ.tapes 2) h2 y → Dig y → τ.tapes 2 (h2 + y.length) = .blank →
    ∃ τ', AutoRun 25 (adderStep neg) q τ τ' (max x.length y.length + 1) ∧
      AdderPost τ τ' h1 (max x.length y.length) y.length
        (ev la (x.map bitOf) + ev lb (y.map (adBv neg)) + c)
  | [], [], τ, q, c, la, lb, h1, h2, hq, hdec, hc, hla, hlb, hcons, hh, _, _, hbl, hh2, _, _,
      hbl2 => by
    have hb : τ.scan.b = .blank := by simpa [hh] using hbl
    have hb2 : τ.scan.c = .blank := by simpa [hh2] using hbl2
    have hstep : adderStep neg q τ.scan =
        (⟨τ.scan.a, symOfBit (la + lb + c), τ.scan.c, .stay, .stay, .stay⟩, none) := by
      rw [hdec, adBoth, if_neg (by rw [hb]; simp), if_neg (by rw [hb]; simp),
        if_neg (by rw [hb2]; simp)]
    exact ⟨_, adRun_exit hq hstep,
      (AdderPost.exit hh (symOfBit_dig _)).congr rfl (by simp)
        (by rw [adSign_val (hcons rfl rfl)]; simp)⟩
  | [], u :: y, τ, q, c, la, lb, h1, h2, hq, hdec, hc, hla, hlb, _, hh, _, _, hbl, hh2, hseg2,
      hdig2, hbl2 => by
    have hb : τ.scan.b = .blank := by simpa [hh] using hbl
    obtain ⟨hu0, hseg2'⟩ := seg_cons.1 hseg2
    have hud := hdig2.head
    have hb2 : τ.scan.c = u := by simp [hh2, hu0]
    have hunb : u ≠ .blank := by rcases hud with rfl | rfl <;> simp
    have hu1 := adBv_le neg u
    have hstep : adderStep neg q τ.scan =
        (⟨τ.scan.a, symOfBit (la + adBv neg u + c), τ.scan.c, .stay, .left, .right⟩,
          some (adP2b ((la + adBv neg u + c) / 2) la (adBv neg u))) := by
      rw [hdec, adBoth, if_neg (by rw [hb]; simp), if_neg (by rw [hb]; simp), hb2, if_pos hunb]
    have hbl2' : τ.tapes 2 (h2 + 1 + y.length) = .blank := by
      rw [← hbl2]; congr 1; simp; ring
    obtain ⟨τ', hrun, hpost⟩ := run_P2b neg y
      (((τ.write 1 (symOfBit (la + adBv neg u + c))).moveBy 1 (-1)).moveBy 2 Move.right.offset)
      ((la + adBv neg u + c) / 2) la (adBv neg u) (h1 - 1) (h2 + 1) (by omega) hla hu1
      (fun _ => adCons_next hla hu1 hc) (by simp [hh]; ring) (by simp [hh2])
      (by simpa using hseg2') hdig2.tail (by simpa using hbl2')
    refine ⟨τ', adRun_congr (adRun_step hq hstep hrun) (by simp), ?_⟩
    refine (AdderPost.step Move.right hh (symOfBit_dig _) hpost).congr (by simp)
      (by simp; ring) ?_
    rw [bitOf_symOfBit]; simp only [List.map_cons, List.map_nil, ev_cons, ev_nil]
    push_cast; omega
  | s :: x, [], τ, q, c, la, lb, h1, h2, hq, hdec, hc, hla, hlb, _, hh, hseg, hdig, hbl, hh2,
      _, _, hbl2 => by
    obtain ⟨hs0, hseg'⟩ := segL_cons.1 hseg
    have hsd := hdig.head
    have hb : τ.scan.b = s := by simp [hh, hs0]
    have hsnb : s ≠ .blank := by rcases hsd with rfl | rfl <;> simp
    have hs1 := bitOf_le s
    have hb2 : τ.scan.c = .blank := by simpa [hh2] using hbl2
    have hstep : adderStep neg q τ.scan =
        (⟨τ.scan.a, symOfBit (bitOf s + lb + c), τ.scan.c, .stay, .left, .stay⟩,
          some (adP2a ((bitOf s + lb + c) / 2) lb (bitOf s))) := by
      rw [hdec, adBoth, if_neg (by rw [hb2]; simp), hb, if_pos hsnb]
    have hbl' : τ.tapes 1 (h1 - 1 - x.length) = .blank := by
      rw [← hbl]; congr 1; simp; ring
    obtain ⟨τ', hrun, hpost⟩ := run_P2a neg x
      (((τ.write 1 (symOfBit (bitOf s + lb + c))).moveBy 1 (-1)).moveBy 2 Move.stay.offset)
      ((bitOf s + lb + c) / 2) lb (bitOf s) (h1 - 1) (by omega) hlb hs1
      (fun _ => adCons_next hs1 hlb hc) (by simp [hh]; ring)
      (by
        simp only [Tapes.moveBy_tapes, Tapes.write_tapes, Function.update_self, hh]
        exact hseg'.congr fun p hp _ => Function.update_of_ne (by omega) _ _)
      hdig.tail
      (by
        simp only [Tapes.moveBy_tapes, Tapes.write_tapes, Function.update_self, hh]
        rw [Function.update_of_ne (by omega)]; exact hbl')
    refine ⟨τ', adRun_congr (adRun_step hq hstep hrun) (by simp), ?_⟩
    refine (AdderPost.step Move.stay hh (symOfBit_dig _) hpost).congr (by simp) (by simp) ?_
    rw [bitOf_symOfBit]; simp only [List.map_cons, List.map_nil, ev_cons, ev_nil]
    push_cast; omega
  | s :: x, u :: y, τ, q, c, la, lb, h1, h2, hq, hdec, hc, hla, hlb, _, hh, hseg, hdig, hbl,
      hh2, hseg2, hdig2, hbl2 => by
    obtain ⟨hs0, hseg'⟩ := segL_cons.1 hseg
    have hsd := hdig.head
    have hb : τ.scan.b = s := by simp [hh, hs0]
    have hsnb : s ≠ .blank := by rcases hsd with rfl | rfl <;> simp
    have hs1 := bitOf_le s
    obtain ⟨hu0, hseg2'⟩ := seg_cons.1 hseg2
    have hud := hdig2.head
    have hb2 : τ.scan.c = u := by simp [hh2, hu0]
    have hunb : u ≠ .blank := by rcases hud with rfl | rfl <;> simp
    have hu1 := adBv_le neg u
    have hstep : adderStep neg q τ.scan =
        (⟨τ.scan.a, symOfBit (bitOf s + adBv neg u + c), τ.scan.c, .stay, .left, .right⟩,
          some (adP1 ((bitOf s + adBv neg u + c) / 2) (bitOf s) (adBv neg u))) := by
      rw [hdec, adBoth, hb, hb2, if_pos ⟨hsnb, hunb⟩]
    have hbl' : τ.tapes 1 (h1 - 1 - x.length) = .blank := by
      rw [← hbl]; congr 1; simp; ring
    have hbl2' : τ.tapes 2 (h2 + 1 + y.length) = .blank := by
      rw [← hbl2]; congr 1; simp; ring
    have hc' : (bitOf s + adBv neg u + c) / 2 ≤ 1 := by omega
    obtain ⟨τ', hrun, hpost⟩ := run_both neg x y
      (((τ.write 1 (symOfBit (bitOf s + adBv neg u + c))).moveBy 1 (-1)).moveBy 2
        Move.right.offset)
      (adP1 ((bitOf s + adBv neg u + c) / 2) (bitOf s) (adBv neg u))
      ((bitOf s + adBv neg u + c) / 2) (bitOf s) (adBv neg u) (h1 - 1) (h2 + 1)
      (adP1_lt hc' hs1 hu1) (fun s' => adderStep_P1 neg s' hc' hs1 hu1) hc' hs1 hu1
      (fun _ _ => adCons_next hs1 hu1 hc) (by simp [hh]; ring)
      (by
        simp only [Tapes.moveBy_tapes, Tapes.write_tapes, Function.update_self, hh]
        exact hseg'.congr fun p hp _ => Function.update_of_ne (by omega) _ _)
      hdig.tail
      (by
        simp only [Tapes.moveBy_tapes, Tapes.write_tapes, Function.update_self, hh]
        rw [Function.update_of_ne (by omega)]; exact hbl')
      (by simp [hh2]) (by simpa using hseg2') hdig2.tail (by simpa using hbl2')
    refine ⟨τ', adRun_congr (adRun_step hq hstep hrun) (by simp), ?_⟩
    refine (AdderPost.step Move.right hh (symOfBit_dig _) hpost).congr (by simp)
      (by simp; ring) ?_
    rw [bitOf_symOfBit]; simp only [List.map_cons, ev_cons]; push_cast; omega

/-! ## `normalize` -/

/-- The body of `trimLoop`'s loop. -/
def trimBody : MStmt := mv 1 L ;; wr 1 bl ;; mv 1 Rt ;; mv 1 Rt

theorem exec_trimBody (τ : Tapes) (h : ℤ) (f : ℤ → Symbol) :
    MExec trimBody (τ.set 1 h f) (τ.set 1 (h + 1) (Function.update f (h - 1) bl)) 4 := by
  refine (MExec.seq (exec_mvL_at τ 1 h f) (MExec.seq (exec_wr_at τ 1 (h - 1) f bl)
    (MExec.seq (exec_mvR_at τ 1 (h - 1) _) (exec_mvR_at τ 1 (h - 1 + 1) _)))).congr ?_ rfl
  congr 1; ring

/-- The loop of `trimLoop s` on an accumulator `l ++ [s]`, the head on the cell right of
the sign cell: redundant leading digits are erased, leaving the canonical string
`l' ++ [s]` of the same value; the head ends on the cell right of the new sign cell. -/
theorem exec_trimWhile (τ : Tapes) (s : Symbol) (hs : s = .zero ∨ s = .one) :
    ∀ (l : List Symbol) (f : ℤ → Symbol), Dig l → AccLay f (l ++ [s]) → f (-1) = .blank →
      ∃ (l' : List Symbol) (f' : ℤ → Symbol) (t : ℕ),
        MExec (.while (is 1 s) trimBody) (τ.set 1 (-2 - l.length + 1) f)
          (τ.set 1 (-2 - l'.length + 1) f') t ∧
        AccLay f' (l' ++ [s]) ∧ (∀ p : ℤ, -1 ≤ p → f' p = f p) ∧ Dig l' ∧
        l'.getLast? ≠ some s ∧ sval (l' ++ [s]) = sval (l ++ [s]) ∧
        t + 5 * l'.length ≤ 5 * l.length + 1 := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro f _ ha hgap
    refine ⟨[], f, 1, ?_, ha, fun _ _ => rfl, fun x hx => by simp at hx, by simp, rfl, by simp⟩
    refine exec_while_is_done ?_
    have : s ≠ .blank := by rcases hs with rfl | rfl <;> simp
    simpa [hgap] using this.symm
  | append_singleton l e ih =>
    intro f hd ha hgap
    have hdl : Dig l := fun x hx => hd x (List.mem_append_left _ hx)
    have hcell : f (-2 - l.length) = e := by
      have := ha.cell (i := l.length) (by simp)
      simpa using this
    have hpos : (-2 - ((l ++ [e]).length : ℤ) + 1) = -2 - l.length := by
      simp; ring
    rw [hpos]
    by_cases he : e = s
    · subst he
      have ha1 : AccLay (Function.update f (-2 - (l.length : ℤ) - 1) bl) (l ++ [e]) := by
        refine ⟨fun i hi => ?_, fun p hp => ?_, fun x hx => ha.nb x (List.mem_append_left _ hx)⟩
        · have hi' : i ≤ l.length := by simp at hi; omega
          rw [Function.update_of_ne (by omega)]
          have := ha.cell (i := i) (by simp; omega)
          rw [this, List.getElem_append_left hi]
        · simp only [List.length_append, List.length_cons, List.length_nil] at hp
          by_cases hpe : p = -2 - (l.length : ℤ) - 1
          · rw [hpe, Function.update_self]
          · rw [Function.update_of_ne hpe]
            exact ha.accEnd p (by simp; omega)
      obtain ⟨l', f', t, hex, ha', hfr, hd', hlast, hval, ht⟩ := ih _ hdl ha1
        (by rw [Function.update_of_ne (by omega)]; exact hgap)
      refine ⟨l', f', 4 + t + 1, ?_, ha', ?_, hd', hlast, ?_, ?_⟩
      · exact exec_while_is_step (by simpa using hcell) (exec_trimBody τ _ f) hex
      · intro p hp
        rw [hfr p hp, Function.update_of_ne (by omega)]
      · rw [hval, sval_append_sign (l := l ++ [e]) (by simp) e (by simp)]
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · refine ⟨l ++ [e], f, 1, ?_, ha, fun _ _ => rfl, hd, ?_, rfl, by omega⟩
      · rw [hpos]
        exact exec_while_is_done (by simpa using fun h => he (hcell.symm.trans h))
      · simpa using he

/-- `normalize` on any digit string `r`, started on its sign cell: the accumulator
becomes the canonical string of the same value and the head returns to cell -2. -/
theorem exec_normalize {τ : Tapes} {r : List Symbol} (hr : r ≠ []) (hd : Dig r)
    (hh : τ.heads 1 = -2 - ((r.length - 1 : ℕ) : ℤ)) (ha : AccLay (τ.tapes 1) r)
    (hgap : τ.tapes 1 (-1) = .blank) :
    ∃ f' t, MExec normalize τ (τ.set 1 (-2) f') t ∧ AccLay f' (canon (sval r)) ∧
      (∀ p : ℤ, -1 ≤ p → f' p = τ.tapes 1 p) ∧ t ≤ 5 * r.length + 5 := by
  obtain ⟨l, s, rfl⟩ : ∃ l s, r = l ++ [s] :=
    ⟨r.dropLast, r.getLast hr, (List.dropLast_append_getLast hr).symm⟩
  have hdl : Dig l := fun x hx => hd x (List.mem_append_left _ hx)
  have hs : s = .zero ∨ s = .one := hd s (by simp)
  have hh' : τ.heads 1 = -2 - l.length := by
    rw [hh]; simp
  have hscan : τ.tapes 1 (τ.heads 1) = s := by
    rw [hh']
    have := ha.cell (i := l.length) (by simp)
    simpa using this
  have e1 : MExec (mv 1 Rt) τ (τ.set 1 (-2 - l.length + 1) (τ.tapes 1)) 1 :=
    (exec_mv' hh' rfl Rt).congr (by simp) rfl
  obtain ⟨l', f', t, e2, ha', hfr, hd', hlast, hval, ht⟩ :=
    exec_trimWhile τ s hs l (τ.tapes 1) hdl ha hgap
  have e3 := exec_homeA_at τ (h := -2 - (l'.length : ℤ) + 1) (f := f') (j := l'.length)
    (fun i hi => by
      have := ha'.cell_ne_blank (i := l'.length - 1 - i) (by simp; omega)
      rwa [show (-2 : ℤ) - ((l'.length - 1 - i : ℕ) : ℤ) = -2 - (l'.length : ℤ) + 1 + i by
        omega] at this)
    (by
      rw [show (-2 - (l'.length : ℤ) + 1 + l'.length) = -1 by ring, hfr (-1) le_rfl]
      exact hgap)
  rw [show (-2 - (l'.length : ℤ) + 1 + l'.length - 1) = -2 by ring] at e3
  have etrim : MExec (trimLoop s) τ (τ.set 1 (-2 - l'.length + 1) f') (1 + t) :=
    MExec.seq e1 e2
  have eite : MExec (.ite (is 1 z) (trimLoop z) (trimLoop o)) τ
      (τ.set 1 (-2 - l'.length + 1) f') (1 + t + 1) := by
    rcases hs with rfl | rfl
    · exact exec_ite_is_pos hscan etrim
    · exact exec_ite_is_neg (by rw [hscan]; simp) etrim
  refine ⟨f', _, MExec.seq eite e3, ?_, hfr, ?_⟩
  · rw [← hval, canon_sval_snoc l' s hd' hs hlast]; exact ha'
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega

end Mc

/-! ## Addition and subtraction into the accumulator -/

/-- `adder neg ;; normalize`: the value `b` stored on tape 2 from `vpos` is added to
(or subtracted from) the accumulator. -/
theorem exec_addNorm (neg : Bool) (τ : Tapes) (a b : ℤ) (vpos : ℤ)
    (hh1 : τ.heads 1 = -2) (hacc : AccLay (τ.tapes 1) (canon a))
    (hgap : τ.tapes 1 (-1) = Symbol.blank)
    (hh2 : τ.heads 2 = vpos) (hval : Seg (τ.tapes 2) vpos (canon b))
    (hend : τ.tapes 2 (vpos + (canon b).length) = Symbol.blank) :
    ∃ τ' t, MExec (Mc.adder neg ;; Mc.normalize) τ τ' t ∧
      τ'.heads 1 = -2 ∧ AccLay (τ'.tapes 1) (canon (if neg then a - b else a + b)) ∧
      (∀ p : ℤ, -1 ≤ p → τ'.tapes 1 p = τ.tapes 1 p) ∧
      τ'.heads 0 = τ.heads 0 ∧ τ'.tapes 0 = τ.tapes 0 ∧
      τ'.tapes 2 = τ.tapes 2 ∧ τ'.heads 2 = vpos + (canon b).length ∧
      t ≤ 20 * ((canon a).length + (canon b).length) + 40 := by
  obtain ⟨τ1, hrun, hpost⟩ :=
    Mc.run_both neg (canon a) (canon b) τ 0 (if neg then 1 else 0) 0 0 (-2) vpos (by norm_num)
      (Mc.adderStep_zero neg) (by split_ifs <;> omega) (by omega) (by omega)
      (fun h => absurd h (canon_ne_nil a)) hh1 hacc.acc (dig_canon a) hacc.left_blank hh2 hval
      (dig_canon b) hend
  obtain ⟨r, hrlen, hrdig, hrval, hrseg, hrfr, h1h1, h1h2, h1t2, h1h0, h1t0⟩ := hpost
  have hv : sval r = if neg then a - b else a + b := by
    rw [hrval]
    have ha : ev 0 ((canon a).map Mc.bitOf) = a := sval_canon a
    have hb : ev 0 ((canon b).map (Mc.adBv neg)) = if neg then -1 - b else b := by
      cases neg
      · exact sval_canon b
      · have h := ev_compl Mc.bitOf Mc.bitOf_le (canon b) 0 (by omega)
        have hb' : ev 0 ((canon b).map Mc.bitOf) = b := sval_canon b
        rw [hb'] at h
        rw [← h]
        exact ev_of_ne_nil (by simpa using canon_ne_nil b) _ _
    rw [ha, hb]; cases neg <;> simp; ring
  have hrne : r ≠ [] := by
    intro h; rw [h] at hrlen; simp at hrlen
  have hla : (canon a).length ≤ max (canon a).length (canon b).length := le_max_left _ _
  have ha1 : AccLay (τ1.tapes 1) r := by
    refine ⟨hrseg, fun p hp => ?_, hrdig.ne_blank⟩
    rw [hrfr p (Or.inr (by omega))]
    exact hacc.accEnd p (by omega)
  have hgap1 : τ1.tapes 1 (-1) = Symbol.blank := by
    rw [hrfr (-1) (Or.inl (by norm_num))]; exact hgap
  obtain ⟨f', t, hnorm, hacc', hfr', ht⟩ := Mc.exec_normalize hrne hrdig
    (by rw [h1h1, hrlen]; simp) ha1 hgap1
  refine ⟨τ1.set 1 (-2) f', _, MExec.seq (MExec.auto hrun) hnorm, by simp, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← hv]; simpa using hacc'
  · intro p hp
    simp only [Tapes.set_tapes, Function.update_self]
    rw [hfr' p hp, hrfr p (Or.inl (by omega))]
  · simpa using h1h0
  · simpa using h1t0
  · simpa using h1t2
  · simpa [hh2] using h1h2
  · have hm : max (canon a).length (canon b).length ≤ (canon a).length + (canon b).length :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega

-- #print axioms exec_addNorm
-- 'HermiteSVP.Candidate.exec_addNorm' depends on axioms: [propext, Classical.choice, Quot.sound]

end HermiteSVP.Candidate
