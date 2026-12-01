import TuringCandidate.Correct
import TuringCandidate.CompileProg
import TuringCandidate.Rep
import TuringCandidate.Closed

/-!
# Assembly of the certificate

`certificate_of` derives the challenge certificate (with exponent 9) for the
table of `Mc.machine vmProgram` from two statements:

* `AlgorithmSpec`: the structured program outputs the encoding of `answer B`
  within `K (ℓ+1)^D 8^n` instructions (`ℓ` = input length);
* `MachineSpec`: the microprogram simulates any halting run of `vmProgram` of
  `t` instructions within `C (t + ℓ + 1)^3` machine steps.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-- The program does what `answer` says, in single-exponential instruction count. -/
def AlgorithmSpec : Prop :=
  ∃ K D : ℕ, ∀ (n : ℕ) (_ : 0 < n) (B : Basis n), B.det ≠ 0 →
    ∃ s' t, Exec procedures algorithm (linit ((encodeInput B).map symBool)) s' t ∧
      s'.out = (encodeOutput (answer B)).map symBool ∧
      t ≤ K * ((encodeInput B).length + 1) ^ D * 8 ^ n

/-- The microprogram simulates halting runs of the register program in cubic time. -/
def MachineSpec : Prop :=
  ∃ C : ℕ, ∀ (inp : List Symbol), inp ≠ [] → (∀ x ∈ inp, x ≠ Symbol.blank) →
    ∀ (t : ℕ) (v : VState), VRuns vmProgram t (vinit (inp.map symBool)) v → VHalted vmProgram v →
      ∃ τ' T, MExec (Mc.machine vmProgram) (inputTapes inp) τ' T ∧ FinalTapes τ' v.out ∧
        T ≤ C * (t + inp.length + 1) ^ 3

/-- The delivered program. -/
def theProgram : Program := tableProgram (Mc.machine vmProgram)

/-! ## Encoding facts -/

theorem encodeNat_no_blank (k : ℕ) : ∀ x ∈ encodeNat k, x ≠ Symbol.blank := by
  intro x hx
  simp only [encodeNat, List.mem_append, List.mem_replicate, List.mem_singleton,
    List.mem_map] at hx
  rcases hx with (⟨_, rfl⟩ | rfl) | ⟨d, _, rfl⟩
  · simp
  · simp
  · split <;> simp

theorem encodeInt_no_blank (z : ℤ) : ∀ x ∈ encodeInt z, x ≠ Symbol.blank := by
  intro x hx
  simp only [encodeInt, List.mem_cons] at hx
  rcases hx with rfl | hx
  · split <;> simp
  · exact encodeNat_no_blank _ x hx

theorem encodeInput_no_blank {n : ℕ} (B : Basis n) : ∀ x ∈ encodeInput B, x ≠ Symbol.blank := by
  intro x hx
  simp only [encodeInput, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | ⟨i, _, j, _, hx⟩
  · exact encodeNat_no_blank _ x hx
  · exact encodeInt_no_blank _ x hx

theorem encodeOutput_no_blank {n : ℕ} (v : Vector n) : ∀ x ∈ encodeOutput v, x ≠ Symbol.blank := by
  intro x hx
  simp only [encodeOutput, List.mem_flatMap] at hx
  obtain ⟨i, _, hx⟩ := hx
  exact encodeInt_no_blank _ x hx

theorem encodeInput_ne_nil {n : ℕ} (B : Basis n) : encodeInput B ≠ [] := by
  simp [encodeInput, encodeNat]

theorem boolSym_symBool {x : Symbol} (h : x ≠ Symbol.blank) : boolSym (symBool x) = x := by
  cases x <;> simp_all [boolSym, symBool]

theorem map_boolSym_symBool {l : List Symbol} (h : ∀ x ∈ l, x ≠ Symbol.blank) :
    (l.map symBool).map boolSym = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨boolSym_symBool (h a (by simp)), ih fun x hx => h x (by simp [hx])⟩

theorem length_encodeNat (k : ℕ) : (encodeNat k).length = 2 * (Nat.digits 2 k).length + 1 := by
  simp [encodeNat]; omega

theorem length_encodeInt' (z : ℤ) :
    (encodeInt z).length = 2 * (Nat.digits 2 z.natAbs).length + 2 := by
  simp [encodeInt, length_encodeNat]

theorem digits_length_le_of_lt {k b : ℕ} (h : k < 2 ^ b) : (Nat.digits 2 k).length ≤ b := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [Nat.length_digits 2 k (by norm_num) hk]
    exact Nat.lt_succ_iff.mp (by
      have := (Nat.log_lt_iff_lt_pow (b := 2) (by norm_num) hk).mpr h
      omega)

theorem digits_length_le_self (k : ℕ) : (Nat.digits 2 k).length ≤ k :=
  digits_length_le_of_lt (Nat.lt_two_pow_self)

/-- The input is short: at most `8 n² b` symbols, counting one extra. -/
theorem length_encodeInput_le {n : ℕ} (hn : 0 < n) (B : Basis n) (bits : ℕ) (hb : 1 ≤ bits)
    (hfit : EntriesFit bits B) : (encodeInput B).length + 1 ≤ 8 * (n * bits) ^ 2 := by
  have hrow : ∀ i : Fin n, ((List.finRange n).flatMap fun j => encodeInt (B i j)).length
      ≤ n * (2 * bits + 2) := by
    intro i
    rw [List.length_flatMap]
    calc ((List.finRange n).map fun j => (encodeInt (B i j)).length).sum
        ≤ ((List.finRange n).map fun _ => 2 * bits + 2).sum := by
          apply List.sum_le_sum
          intro j _
          rw [length_encodeInt']
          have := digits_length_le_of_lt (hfit i j)
          omega
      _ = n * (2 * bits + 2) := by simp
  have hall : ((List.finRange n).flatMap fun i =>
      (List.finRange n).flatMap fun j => encodeInt (B i j)).length ≤ n * (n * (2 * bits + 2)) := by
    rw [List.length_flatMap]
    calc ((List.finRange n).map fun i =>
          ((List.finRange n).flatMap fun j => encodeInt (B i j)).length).sum
        ≤ ((List.finRange n).map fun _ => n * (2 * bits + 2)).sum := by
          apply List.sum_le_sum
          intro i _
          exact hrow i
      _ = n * (n * (2 * bits + 2)) := by simp
  have hlen : (encodeInput B).length ≤ (2 * n + 1) + n * (n * (2 * bits + 2)) := by
    simp only [encodeInput, List.length_append, length_encodeNat]
    have := digits_length_le_self n
    omega
  have h1 : 1 ≤ n * bits := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hbb : n * n * bits ≤ (n * bits) ^ 2 := by
    have : n * n * bits ≤ n * n * (bits * bits) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_self bits)
    calc n * n * bits ≤ n * n * (bits * bits) := this
      _ = (n * bits) ^ 2 := by ring
  have hn2 : n * n ≤ (n * bits) ^ 2 := by
    calc n * n ≤ n * n * bits := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (n * bits) ^ 2 := hbb
  nlinarith [hlen, hbb, hn2, hnn]

/-! ## The certificate -/

theorem initial_eq {n : ℕ} (B : Basis n) :
    initial B = (inputTapes (encodeInput B)).config (.running 0) := rfl

/-- One run of the machine on `B`: it halts with the encoding of `answer B`. -/
theorem produces_answer (hA : AlgorithmSpec) (hM : MachineSpec) :
    ∃ K D C : ℕ, ∀ (n : ℕ) (_ : 0 < n) (B : Basis n), B.det ≠ 0 →
      ∃ steps : ℕ, Produces theProgram B steps (answer B) ∧
        steps ≤ C * (K * ((encodeInput B).length + 1) ^ D * 8 ^ n +
          (encodeInput B).length + 1) ^ 3 := by
  obtain ⟨K, D, hA⟩ := hA
  obtain ⟨C, hM⟩ := hM
  refine ⟨K, D, C, fun n hn B hdet => ?_⟩
  obtain ⟨s', t, hexec, hout, ht⟩ := hA n hn B hdet
  obtain ⟨v', hruns, hagree, hhalt⟩ :=
    vmProgram_runs hexec (vinit ((encodeInput B).map symBool)) (agrees_vinit _) rfl rfl
  obtain ⟨τ', T, hmexec, hfinal, hT⟩ :=
    hM (encodeInput B) (encodeInput_ne_nil B) (encodeInput_no_blank B) t v' hruns hhalt
  have hsize : (Mc.machine vmProgram).size ≤ maxStates := by rw [machine_size]; decide
  have hclosed : (Mc.machine vmProgram).Closed := machine_closed
  have hrun := tableProgram_runs (Mc.machine vmProgram) hclosed hsize hmexec
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · show (run theProgram T (initial B)).control = .halted
    rw [initial_eq, theProgram, hrun]; rfl
  · show (run theProgram T (initial B)).tapes 1 = tapeOf (encodeOutput (answer B))
    rw [initial_eq, theProgram, hrun]
    have : τ'.tapes 1 = tapeOf (v'.out.map boolSym) := hfinal
    show τ'.tapes 1 = _
    rw [this, hagree.2.2, hout, map_boolSym_symBool (encodeOutput_no_blank _)]
  · calc T ≤ C * (t + (encodeInput B).length + 1) ^ 3 := hT
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        omega

theorem theProgram_valid : theProgram.Valid :=
  tableProgram_valid _ machine_closed (by rw [machine_size]; decide) (by rw [machine_size]; decide)

/-- The challenge certificate with exponent 9, from the two remaining statements. -/
theorem certificate_of (hA : AlgorithmSpec) (hM : MachineSpec) :
    Certificate theProgram 9 := by
  obtain ⟨K, D, C, hP⟩ := produces_answer hA hM
  refine ⟨theProgram_valid, ?_, by norm_num, 6 * (D + 1), ?_⟩
  · intro n hn B hdet
    obtain ⟨steps, hprod, -⟩ := hP n hn B hdet
    exact ⟨steps, answer B, hprod, answer_shortVector hn B hdet⟩
  · intro ε hε
    refine ⟨(C * (K + 1) ^ 3 * 8 ^ (3 * (D + 1)) : ℕ) + 1, by positivity, 1, le_rfl, ?_⟩
    intro n hn bits hbits B hdet hfit
    obtain ⟨steps, hprod, hsteps⟩ := hP n (by omega) B hdet
    refine ⟨steps, answer B, hprod, answer_shortVector (by omega) B hdet, ?_⟩
    set L := (encodeInput B).length + 1 with hL
    set M := 8 * (n * bits) ^ 2 with hM'
    have hLM : L ≤ M := length_encodeInput_le (by omega) B bits hbits hfit
    have hM1 : 1 ≤ M := by
      have : 1 ≤ n * bits := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have : 1 ≤ (n * bits) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have h8 : 1 ≤ 8 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have hinner : K * L ^ D * 8 ^ n + (encodeInput B).length + 1 ≤ (K + 1) * M ^ (D + 1) * 8 ^ n := by
      have h1 : K * L ^ D * 8 ^ n ≤ K * M ^ (D + 1) * 8 ^ n := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        calc L ^ D ≤ M ^ D := Nat.pow_le_pow_left hLM D
          _ ≤ M ^ (D + 1) := Nat.pow_le_pow_right hM1 (by omega)
      have h2 : L ≤ M ^ (D + 1) * 8 ^ n := by
        calc L ≤ M := hLM
          _ = M ^ 1 * 1 := by ring
          _ ≤ M ^ (D + 1) * 8 ^ n :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hM1 (by omega)) h8
      calc K * L ^ D * 8 ^ n + (encodeInput B).length + 1 = K * L ^ D * 8 ^ n + L := by omega
        _ ≤ K * M ^ (D + 1) * 8 ^ n + M ^ (D + 1) * 8 ^ n := Nat.add_le_add h1 h2
        _ = (K + 1) * M ^ (D + 1) * 8 ^ n := by ring
    have hnat : steps ≤ C * (K + 1) ^ 3 * 8 ^ (3 * (D + 1)) * (n * bits) ^ (6 * (D + 1)) * 2 ^ (9 * n) := by
      calc steps ≤ C * (K * L ^ D * 8 ^ n + (encodeInput B).length + 1) ^ 3 := hsteps
        _ ≤ C * ((K + 1) * M ^ (D + 1) * 8 ^ n) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hinner 3)
        _ = C * (K + 1) ^ 3 * 8 ^ (3 * (D + 1)) * (n * bits) ^ (6 * (D + 1)) * 2 ^ (9 * n) := by
          rw [hM']
          have e8 : (8 : ℕ) ^ n = 2 ^ (3 * n) := by rw [pow_mul]; norm_num
          rw [e8]
          ring
    have hreal : (steps : ℝ) ≤ ((C * (K + 1) ^ 3 * 8 ^ (3 * (D + 1)) : ℕ) : ℝ) *
        ((n : ℝ) * bits) ^ (6 * (D + 1)) * (2 : ℝ) ^ (9 * n) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at this ⊢
      exact this
    have hpow : (2 : ℝ) ^ (9 * n) ≤ (2 : ℝ) ^ (((9 : ℝ) + ε) * n) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have : (0 : ℝ) ≤ ε * n := by positivity
      linarith
    have hnb : (0 : ℝ) ≤ ((n : ℝ) * bits) ^ (6 * (D + 1)) := by positivity
    calc (steps : ℝ) ≤ ((C * (K + 1) ^ 3 * 8 ^ (3 * (D + 1)) : ℕ) : ℝ) *
          ((n : ℝ) * bits) ^ (6 * (D + 1)) * (2 : ℝ) ^ (9 * n) := hreal
      _ ≤ (((C * (K + 1) ^ 3 * 8 ^ (3 * (D + 1)) : ℕ) : ℝ) + 1) *
          ((n : ℝ) * bits) ^ (6 * (D + 1)) * (2 : ℝ) ^ (9 * n) := by
        gcongr
        linarith
      _ ≤ (((C * (K + 1) ^ 3 * 8 ^ (3 * (D + 1)) : ℕ) : ℝ) + 1) *
          ((n : ℝ) * bits) ^ (6 * (D + 1)) * (2 : ℝ) ^ (((9 : ℝ) + ε) * n) := by
        gcongr
      _ = _ := by push_cast; ring

end HermiteSVP.Candidate
