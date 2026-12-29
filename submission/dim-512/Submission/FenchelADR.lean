import Submission.FPSlideDualCut144

/-!
# Ultra-Fast `O(nnz)` Pure-`Nat` Smooth `Fenchel-ADR v3` & Shift-Reduction Verifier

Zero-binary-cost, **100% pure-`Nat`**, **ZERO `Nat.brecOn`**, **ZERO `if/ite`** convex dual verifier:
1. **Pure-`match` CE Tables (`lnGb144Match`, `lnClamp144Match`)**: eliminates all `@ite` / `Decidable`
   overhead (`>14×` faster lookups in Lean's kernel).
2. **MSB-First Unrolled `E4Tree` (depth 4 = 256 coords), `M5Tree` (depth 5 = 1024 row margins),
   `Row4Tree` (depth 5 = 1024 rows)**: unrolled `Nat.blt` binary dispatch with ZERO `Nat.mod`,
   ZERO `Nat.div`, and ZERO `Nat.brecOn` / `Tree.brecOn`!
3. **`O(nnz)` Unrolled 4-Level In-Order Jump Sweeps (`sweepE4`, `sweepE4ADR`)**: skips empty `.zero`
   subtrees in `O(1)` via exact arithmetic-series formulas and `O(1)` second-difference (`Δ²`)
   piecewise-linear `mgnLll` accumulation!
4. **O(1) `.prevLLL`, `.lllTrim`, `.lllClamp`, `.cutLLL` Box Witnesses** + sparse inline `.poly`.
5. **Discovery #1 (`ShiftReduceCert`) & Discovery #2 (`Smooth Box-Fenchel-ADR + Hybrid Tree`)**:
   supports both `StdSD` (`isFullSD = false`) and `FullSD` (`isFullSD = true`), arbitrary `s ≤ 255`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.Gen.FenchelADR

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.Bkz.SlideDualCutTree HermiteSVP.Bkz.Theta3Convex
open HermiteSVP.Gen.FPSlideDualCut106 (lnGb106Fast exp_le_122sq_fast)
open HermiteSVP.Gen.FPSlideDualCut144

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl

def listGetCut : Nat → List (Nat × Bool × Nat) → Option (Nat × Bool × Nat)
  | 0, x :: _ => some x
  | k + 1, _ :: rest => listGetCut k rest
  | _, [] => none

private lemma nat_blt_true' {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

private lemma nat_blt_false' {a b : Nat} (h : ¬(a < b)) : Nat.blt a b = false := by
  cases hb : Nat.blt a b; rfl; exact absurd (Nat.le_of_ble_eq_true hb) h

private lemma nat_ble_false' {a b : Nat} (h : ¬(a ≤ b)) : Nat.ble a b = false := by
  cases hb : Nat.ble a b; rfl; exact absurd (Nat.le_of_ble_eq_true hb) h

private lemma nat_beq_false' {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma blt4_cases {B i : Nat} (hi : i < 4 * B) :
    (i < B ∧ Nat.blt i (2 * B) = true ∧ Nat.blt i B = true) ∨
    (B ≤ i ∧ i < 2 * B ∧ Nat.blt i (2 * B) = true ∧ Nat.blt i B = false) ∨
    (2 * B ≤ i ∧ i < 3 * B ∧ Nat.blt i (2 * B) = false ∧ Nat.blt i (3 * B) = true) ∨
    (3 * B ≤ i ∧ i < 4 * B ∧ Nat.blt i (2 * B) = false ∧ Nat.blt i (3 * B) = false) := by
  by_cases h2 : i < 2 * B
  · by_cases h1 : i < B
    · exact Or.inl ⟨h1, nat_blt_true' h2, nat_blt_true' h1⟩
    · exact Or.inr (Or.inl ⟨by omega, h2, nat_blt_true' h2, nat_blt_false' h1⟩)
  · by_cases h3 : i < 3 * B
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3, nat_blt_false' h2, nat_blt_true' h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, hi, nat_blt_false' h2, nat_blt_false' h3⟩))

/-! ## Section 0: Pure-`match` `lnGb144Match` & `lnClamp144Match` (ZERO `if/ite`) -/

def lnGbQ5Match (d : Nat) : Nat :=
  (match Nat.ble d 121 with | true => (match Nat.ble d 117 with | true => (match Nat.ble d 115 with | true => 44981184 | false => (match Nat.ble d 116 with | true => 45117835 | false => 45253586)) | false => (match Nat.ble d 119 with | true => (match Nat.ble d 118 with | true => 45388404 | false => 45521225) | false => (match Nat.ble d 120 with | true => 45654205 | false => 45786337))) | false => (match Nat.ble d 124 with | true => (match Nat.ble d 122 with | true => 45917557 | false => (match Nat.ble d 123 with | true => 46047941 | false => 46178894)) | false => (match Nat.ble d 126 with | true => (match Nat.ble d 125 with | true => 46304648 | false => 46432451) | false => (match Nat.ble d 127 with | true => 46559391 | false => 46685483))))

def lnGbQ6Match (d : Nat) : Nat :=
  match Nat.ble d 130 with | true => (match Nat.ble d 129 with | true => 46813457 | false => 46939614) | false => (match Nat.ble d 131 with | true => 47066332 | false => 47192584)

def lnGbQ7Match (d : Nat) : Nat :=
  (match Nat.ble d 138 with | true => (match Nat.ble d 135 with | true => (match Nat.ble d 134 with | true => (match Nat.ble d 133 with | true => 47320462 | false => 47447512) | false => 47575143) | false => (match Nat.ble d 137 with | true => (match Nat.ble d 136 with | true => 47693395 | false => 47821486) | false => 47949522)) | false => (match Nat.ble d 141 with | true => (match Nat.ble d 140 with | true => (match Nat.ble d 139 with | true => 48077419 | false => 48195707) | false => 48323228) | false => (match Nat.ble d 143 with | true => (match Nat.ble d 142 with | true => 48450487 | false => 48577494) | false => 48695130)))

def lnClamp144Match (d : Nat) : Nat :=
  match Nat.ble 2 d && Nat.ble d 144 with | true => (match Nat.ble d 73 with | true => (match Nat.ble d 37 with | true => (match Nat.ble d 19 with | true => (match Nat.ble d 10 with | true => (match Nat.ble d 6 with | true => (match Nat.ble d 4 with | true => (match Nat.ble d 3 with | true => (match Nat.ble d 2 with | true => 2883859 | false => 4807468) | false => 6533036) | false => (match Nat.ble d 5 with | true => 8097560 | false => 9528552)) | false => (match Nat.ble d 8 with | true => (match Nat.ble d 7 with | true => 10847024 | false => 12069388) | false => (match Nat.ble d 9 with | true => 13058172 | false => 14027629))) | false => (match Nat.ble d 15 with | true => (match Nat.ble d 13 with | true => (match Nat.ble d 12 with | true => (match Nat.ble d 11 with | true => 14944113 | false => 15813116) | false => 16639315) | false => (match Nat.ble d 14 with | true => 17426731 | false => 18178841)) | false => (match Nat.ble d 17 with | true => (match Nat.ble d 16 with | true => 18898676 | false => 19588893) | false => (match Nat.ble d 18 with | true => 20251833 | false => 20880086)))) | false => (match Nat.ble d 28 with | true => (match Nat.ble d 24 with | true => (match Nat.ble d 22 with | true => (match Nat.ble d 21 with | true => (match Nat.ble d 20 with | true => 21458187 | false => 22017029) | false => 22557855) | false => (match Nat.ble d 23 with | true => 23081790 | false => 23589858)) | false => (match Nat.ble d 26 with | true => (match Nat.ble d 25 with | true => 24082991 | false => 24562042) | false => (match Nat.ble d 27 with | true => 25027794 | false => 25480965))) | false => (match Nat.ble d 33 with | true => (match Nat.ble d 31 with | true => (match Nat.ble d 30 with | true => (match Nat.ble d 29 with | true => 25922216 | false => 26352160) | false => 26771360) | false => (match Nat.ble d 32 with | true => 27180341 | false => 27579589)) | false => (match Nat.ble d 35 with | true => (match Nat.ble d 34 with | true => 27969557 | false => 28350666) | false => (match Nat.ble d 36 with | true => 28723310 | false => 29087857))))) | false => (match Nat.ble d 55 with | true => (match Nat.ble d 46 with | true => (match Nat.ble d 42 with | true => (match Nat.ble d 40 with | true => (match Nat.ble d 39 with | true => (match Nat.ble d 38 with | true => 29444651 | false => 29794015) | false => 30136252) | false => (match Nat.ble d 41 with | true => 30503753 | false => 30821465)) | false => (match Nat.ble d 44 with | true => (match Nat.ble d 43 with | true => 31133272 | false => 31439391) | false => (match Nat.ble d 45 with | true => 31740024 | false => 32035364))) | false => (match Nat.ble d 51 with | true => (match Nat.ble d 49 with | true => (match Nat.ble d 48 with | true => (match Nat.ble d 47 with | true => 32325596 | false => 32610892) | false => 32891419) | false => (match Nat.ble d 50 with | true => 33167331 | false => 33438780)) | false => (match Nat.ble d 53 with | true => (match Nat.ble d 52 with | true => 33705907 | false => 33968847) | false => (match Nat.ble d 54 with | true => 34227731 | false => 34482680)))) | false => (match Nat.ble d 64 with | true => (match Nat.ble d 60 with | true => (match Nat.ble d 58 with | true => (match Nat.ble d 57 with | true => (match Nat.ble d 56 with | true => 34733813 | false => 34981243) | false => 35225076) | false => (match Nat.ble d 59 with | true => 35465417 | false => 35702364)) | false => (match Nat.ble d 62 with | true => (match Nat.ble d 61 with | true => 35936011 | false => 36166449) | false => (match Nat.ble d 63 with | true => 36393765 | false => 36618042))) | false => (match Nat.ble d 69 with | true => (match Nat.ble d 67 with | true => (match Nat.ble d 66 with | true => (match Nat.ble d 65 with | true => 36839361 | false => 37057799) | false => 37273429) | false => (match Nat.ble d 68 with | true => 37486323 | false => 37696550)) | false => (match Nat.ble d 71 with | true => (match Nat.ble d 70 with | true => 37904176 | false => 38109263) | false => (match Nat.ble d 72 with | true => 38311874 | false => 38512067)))))) | false => (match Nat.ble d 109 with | true => (match Nat.ble d 91 with | true => (match Nat.ble d 82 with | true => (match Nat.ble d 78 with | true => (match Nat.ble d 76 with | true => (match Nat.ble d 75 with | true => (match Nat.ble d 74 with | true => 38709900 | false => 38905428) | false => 39098703) | false => (match Nat.ble d 77 with | true => 39289777 | false => 39478700)) | false => (match Nat.ble d 80 with | true => (match Nat.ble d 79 with | true => 39665520 | false => 39850282) | false => (match Nat.ble d 81 with | true => 40033031 | false => 40213812))) | false => (match Nat.ble d 87 with | true => (match Nat.ble d 85 with | true => (match Nat.ble d 84 with | true => (match Nat.ble d 83 with | true => 40392666 | false => 40569633) | false => 40683669) | false => (match Nat.ble d 86 with | true => 40864818 | false => 41044033)) | false => (match Nat.ble d 89 with | true => (match Nat.ble d 88 with | true => 41221353 | false => 41396819) | false => (match Nat.ble d 90 with | true => 41570469 | false => 41742340)))) | false => (match Nat.ble d 100 with | true => (match Nat.ble d 96 with | true => (match Nat.ble d 94 with | true => (match Nat.ble d 93 with | true => (match Nat.ble d 92 with | true => 41912469 | false => 42080890) | false => 42247637) | false => (match Nat.ble d 95 with | true => 42412744 | false => 42576242)) | false => (match Nat.ble d 98 with | true => (match Nat.ble d 97 with | true => 42738162 | false => 42898534) | false => (match Nat.ble d 99 with | true => 43057389 | false => 43214753))) | false => (match Nat.ble d 105 with | true => (match Nat.ble d 103 with | true => (match Nat.ble d 102 with | true => (match Nat.ble d 101 with | true => 43370655 | false => 43525123) | false => 43678181) | false => (match Nat.ble d 104 with | true => 43829856 | false => 43980172)) | false => (match Nat.ble d 107 with | true => (match Nat.ble d 106 with | true => 44129153 | false => 44276824) | false => (match Nat.ble d 108 with | true => 44423206 | false => 44568322))))) | false => (match Nat.ble d 127 with | true => (match Nat.ble d 118 with | true => (match Nat.ble d 114 with | true => (match Nat.ble d 112 with | true => (match Nat.ble d 111 with | true => (match Nat.ble d 110 with | true => 44712194 | false => 44854843) | false => 44996290) | false => (match Nat.ble d 113 with | true => 45136554 | false => 45275655)) | false => (match Nat.ble d 116 with | true => (match Nat.ble d 115 with | true => 45413613 | false => 45550446) | false => (match Nat.ble d 117 with | true => 45686172 | false => 45820810))) | false => (match Nat.ble d 123 with | true => (match Nat.ble d 121 with | true => (match Nat.ble d 120 with | true => (match Nat.ble d 119 with | true => 45954375 | false => 46086886) | false => 46218359) | false => (match Nat.ble d 122 with | true => 46348809 | false => 46478254)) | false => (match Nat.ble d 125 with | true => (match Nat.ble d 124 with | true => 46606707 | false => 46734185) | false => (match Nat.ble d 126 with | true => 46860701 | false => 46986271)))) | false => (match Nat.ble d 136 with | true => (match Nat.ble d 132 with | true => (match Nat.ble d 130 with | true => (match Nat.ble d 129 with | true => (match Nat.ble d 128 with | true => 47110909 | false => 47234627) | false => 47357440) | false => (match Nat.ble d 131 with | true => 47479360 | false => 47600402)) | false => (match Nat.ble d 134 with | true => (match Nat.ble d 133 with | true => 47720576 | false => 47839896) | false => (match Nat.ble d 135 with | true => 47958374 | false => 48076021))) | false => (match Nat.ble d 140 with | true => (match Nat.ble d 138 with | true => (match Nat.ble d 137 with | true => 48192849 | false => 48308869) | false => (match Nat.ble d 139 with | true => 48424093 | false => 48538531)) | false => (match Nat.ble d 142 with | true => (match Nat.ble d 141 with | true => 48652193 | false => 48765092) | false => (match Nat.ble d 143 with | true => 48877235 | false => 48988635))))))) | false => 0



def lnGb144Match (d : Nat) : Nat :=
  match Nat.ble d 114 with
  | true => lnGb106Fast d
  | false =>
      match Nat.ble d 128 with
      | true => lnGbQ5Match d
      | false =>
          match Nat.ble d 132 with
          | true => lnGbQ6Match d
          | false => match Nat.ble d 144 with | true => lnGbQ7Match d | false => 0

private theorem lnGb144Match_all :
    (List.range 145).all (fun d => Nat.beq (lnGb144Match d) (lnGb144Fast d)) = true := by decide

theorem lnGb144Match_eq {d : Nat} (hd : d ≤ 144) : lnGb144Match d = lnGb144Fast d :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp lnGb144Match_all d (List.mem_range.mpr (by omega)))

private theorem lnClamp144Match_all :
    (List.range 145).all (fun d => Nat.beq (lnClamp144Match d) (lnClampNat144 d)) = true := by decide

theorem lnClamp144Match_eq {d : Nat} (hd : d ≤ 144) : lnClamp144Match d = lnClampNat144 d :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp lnClamp144Match_all d (List.mem_range.mpr (by omega)))

/-! ## Section 1: MSB-First Unrolled `E4Tree` (256), `M5Tree` (1024), `Row4Tree` (1024) -/

/-- MSB-first depth-4 sparse 4-way tree storing `(pP, pM, dP, dM)` at each leaf `0..255`. -/
inductive E4Tree where
  | zero
  | leaf (pP pM dP dM : Nat)
  | node (c0 c1 c2 c3 : E4Tree)

def e4Add0 (t : E4Tree) (pP pM dP dM : Nat) : E4Tree :=
  match t with
  | .leaf a b c d => .leaf (Nat.add a pP) (Nat.add b pM) (Nat.add c dP) (Nat.add d dM)
  | _ => .leaf pP pM dP dM

def e4Add1 (t : E4Tree) (i pP pM dP dM : Nat) : E4Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 2 with
      | true => match Nat.blt i 1 with
        | true => .node (e4Add0 c0 pP pM dP dM) c1 c2 c3
        | false => .node c0 (e4Add0 c1 pP pM dP dM) c2 c3
      | false => match Nat.blt i 3 with
        | true => .node c0 c1 (e4Add0 c2 pP pM dP dM) c3
        | false => .node c0 c1 c2 (e4Add0 c3 pP pM dP dM)
  | _ =>
      match Nat.blt i 2 with
      | true => match Nat.blt i 1 with
        | true => .node (e4Add0 .zero pP pM dP dM) .zero .zero .zero
        | false => .node .zero (e4Add0 .zero pP pM dP dM) .zero .zero
      | false => match Nat.blt i 3 with
        | true => .node .zero .zero (e4Add0 .zero pP pM dP dM) .zero
        | false => .node .zero .zero .zero (e4Add0 .zero pP pM dP dM)

def e4Add2 (t : E4Tree) (i pP pM dP dM : Nat) : E4Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 8 with
      | true => match Nat.blt i 4 with
        | true => .node (e4Add1 c0 i pP pM dP dM) c1 c2 c3
        | false => .node c0 (e4Add1 c1 (Nat.sub i 4) pP pM dP dM) c2 c3
      | false => match Nat.blt i 12 with
        | true => .node c0 c1 (e4Add1 c2 (Nat.sub i 8) pP pM dP dM) c3
        | false => .node c0 c1 c2 (e4Add1 c3 (Nat.sub i 12) pP pM dP dM)
  | _ =>
      match Nat.blt i 8 with
      | true => match Nat.blt i 4 with
        | true => .node (e4Add1 .zero i pP pM dP dM) .zero .zero .zero
        | false => .node .zero (e4Add1 .zero (Nat.sub i 4) pP pM dP dM) .zero .zero
      | false => match Nat.blt i 12 with
        | true => .node .zero .zero (e4Add1 .zero (Nat.sub i 8) pP pM dP dM) .zero
        | false => .node .zero .zero .zero (e4Add1 .zero (Nat.sub i 12) pP pM dP dM)

def e4Add3 (t : E4Tree) (i pP pM dP dM : Nat) : E4Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 32 with
      | true => match Nat.blt i 16 with
        | true => .node (e4Add2 c0 i pP pM dP dM) c1 c2 c3
        | false => .node c0 (e4Add2 c1 (Nat.sub i 16) pP pM dP dM) c2 c3
      | false => match Nat.blt i 48 with
        | true => .node c0 c1 (e4Add2 c2 (Nat.sub i 32) pP pM dP dM) c3
        | false => .node c0 c1 c2 (e4Add2 c3 (Nat.sub i 48) pP pM dP dM)
  | _ =>
      match Nat.blt i 32 with
      | true => match Nat.blt i 16 with
        | true => .node (e4Add2 .zero i pP pM dP dM) .zero .zero .zero
        | false => .node .zero (e4Add2 .zero (Nat.sub i 16) pP pM dP dM) .zero .zero
      | false => match Nat.blt i 48 with
        | true => .node .zero .zero (e4Add2 .zero (Nat.sub i 32) pP pM dP dM) .zero
        | false => .node .zero .zero .zero (e4Add2 .zero (Nat.sub i 48) pP pM dP dM)

def e4Add4 (t : E4Tree) (i pP pM dP dM : Nat) : E4Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 128 with
      | true => match Nat.blt i 64 with
        | true => .node (e4Add3 c0 i pP pM dP dM) c1 c2 c3
        | false => .node c0 (e4Add3 c1 (Nat.sub i 64) pP pM dP dM) c2 c3
      | false => match Nat.blt i 192 with
        | true => .node c0 c1 (e4Add3 c2 (Nat.sub i 128) pP pM dP dM) c3
        | false => .node c0 c1 c2 (e4Add3 c3 (Nat.sub i 192) pP pM dP dM)
  | _ =>
      match Nat.blt i 128 with
      | true => match Nat.blt i 64 with
        | true => .node (e4Add3 .zero i pP pM dP dM) .zero .zero .zero
        | false => .node .zero (e4Add3 .zero (Nat.sub i 64) pP pM dP dM) .zero .zero
      | false => match Nat.blt i 192 with
        | true => .node .zero .zero (e4Add3 .zero (Nat.sub i 128) pP pM dP dM) .zero
        | false => .node .zero .zero .zero (e4Add3 .zero (Nat.sub i 192) pP pM dP dM)

def e4Get0 : E4Tree → Nat × Nat × Nat × Nat
  | .leaf a b c d => (a, b, c, d)
  | _ => (0, 0, 0, 0)

def e4Get1 (t : E4Tree) (i : Nat) : Nat × Nat × Nat × Nat :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 2 with
      | true => match Nat.blt i 1 with | true => e4Get0 c0 | false => e4Get0 c1
      | false => match Nat.blt i 3 with | true => e4Get0 c2 | false => e4Get0 c3
  | _ => (0, 0, 0, 0)

def e4Get2 (t : E4Tree) (i : Nat) : Nat × Nat × Nat × Nat :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 8 with
      | true => match Nat.blt i 4 with | true => e4Get1 c0 i | false => e4Get1 c1 (Nat.sub i 4)
      | false => match Nat.blt i 12 with | true => e4Get1 c2 (Nat.sub i 8) | false => e4Get1 c3 (Nat.sub i 12)
  | _ => (0, 0, 0, 0)

def e4Get3 (t : E4Tree) (i : Nat) : Nat × Nat × Nat × Nat :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 32 with
      | true => match Nat.blt i 16 with | true => e4Get2 c0 i | false => e4Get2 c1 (Nat.sub i 16)
      | false => match Nat.blt i 48 with | true => e4Get2 c2 (Nat.sub i 32) | false => e4Get2 c3 (Nat.sub i 48)
  | _ => (0, 0, 0, 0)

def e4Get4 (t : E4Tree) (i : Nat) : Nat × Nat × Nat × Nat :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 128 with
      | true => match Nat.blt i 64 with | true => e4Get3 c0 i | false => e4Get3 c1 (Nat.sub i 64)
      | false => match Nat.blt i 192 with | true => e4Get3 c2 (Nat.sub i 128) | false => e4Get3 c3 (Nat.sub i 192)
  | _ => (0, 0, 0, 0)

private def E4Tree.WF (d : Nat) (t : E4Tree) : Prop :=
  match t, d with
  | .zero, _ => True
  | .leaf _ _ _ _, 0 => True
  | .leaf _ _ _ _, _ + 1 => False
  | .node _ _ _ _, 0 => False
  | .node c0 c1 c2 c3, d + 1 => c0.WF d ∧ c1.WF d ∧ c2.WF d ∧ c3.WF d

private def e4Sem (d : Nat) (t : E4Tree) (i : Nat) : Int × Int :=
  match t, d with
  | .zero, _ => (0, 0)
  | .leaf a b c d, 0 => ((a : Int) - (b : Int), (c : Int) - (d : Int))
  | .leaf _ _ _ _, _ + 1 => (0, 0)
  | .node _ _ _ _, 0 => (0, 0)
  | .node c0 c1 c2 c3, d + 1 =>
      let B := 4 ^ d
      if i < 2 * B then
        if i < B then e4Sem d c0 i else e4Sem d c1 (i - B)
      else
        if i < 3 * B then e4Sem d c2 (i - 2 * B) else e4Sem d c3 (i - 3 * B)

private abbrev e4Pt (t : E4Tree) (k : Nat) : Int := (e4Sem 4 t k).1
private abbrev e4Df (t : E4Tree) (k : Nat) : Int := (e4Sem 4 t k).2

private lemma e4Sem_zero (d k : Nat) : e4Sem d .zero k = (0, 0) := by unfold e4Sem; rfl
private lemma e4WF_zero (d : Nat) : E4Tree.WF d .zero := by unfold E4Tree.WF; trivial

private lemma e4Add0_spec (t : E4Tree) (pP pM dP dM : Nat) (ht : t.WF 0) :
    (e4Add0 t pP pM dP dM).WF 0 ∧
    ∀ k < 1, e4Sem 0 (e4Add0 t pP pM dP dM) k =
      ((e4Sem 0 t k).1 + ((pP : Int) - (pM : Int)), (e4Sem 0 t k).2 + ((dP : Int) - (dM : Int))) := by
  cases t with
  | zero => exact ⟨trivial, fun _ _ => by simp [e4Add0, e4Sem]⟩
  | leaf a b c d => exact ⟨trivial, fun _ _ => by simp [e4Add0, e4Sem]; constructor <;> ring⟩
  | node _ _ _ _ => exact ht.elim

private lemma e4Add_step_spec {d : Nat} {f : E4Tree → Nat → E4Tree} {pP pM dP dM : Nat}
    (hf : ∀ t i, t.WF d → i < 4 ^ d →
      (f t i).WF d ∧
      ∀ k < 4 ^ d, e4Sem d (f t i) k =
        if k = i then ((e4Sem d t k).1 + ((pP : Int) - (pM : Int)), (e4Sem d t k).2 + ((dP : Int) - (dM : Int)))
        else e4Sem d t k)
    (t : E4Tree) (i : Nat) :
    t.WF (d + 1) → i < 4 * 4 ^ d →
    let B := 4 ^ d
    let res := match t with
      | .node c0 c1 c2 c3 =>
          match Nat.blt i (2 * B) with
          | true => match Nat.blt i B with
            | true => E4Tree.node (f c0 i) c1 c2 c3
            | false => E4Tree.node c0 (f c1 (Nat.sub i B)) c2 c3
          | false => match Nat.blt i (3 * B) with
            | true => E4Tree.node c0 c1 (f c2 (Nat.sub i (2 * B))) c3
            | false => E4Tree.node c0 c1 c2 (f c3 (Nat.sub i (3 * B)))
      | _ =>
          match Nat.blt i (2 * B) with
          | true => match Nat.blt i B with
            | true => E4Tree.node (f .zero i) .zero .zero .zero
            | false => E4Tree.node .zero (f .zero (Nat.sub i B)) .zero .zero
          | false => match Nat.blt i (3 * B) with
            | true => E4Tree.node .zero .zero (f .zero (Nat.sub i (2 * B))) .zero
            | false => E4Tree.node .zero .zero .zero (f .zero (Nat.sub i (3 * B)))
    res.WF (d + 1) ∧
    ∀ k < 4 * 4 ^ d, e4Sem (d + 1) res k =
      if k = i then ((e4Sem (d + 1) t k).1 + ((pP : Int) - (pM : Int)), (e4Sem (d + 1) t k).2 + ((dP : Int) - (dM : Int)))
      else e4Sem (d + 1) t k := by
  intro ht hi
  dsimp only []
  set B := 4 ^ d
  have hB : 4 ^ d = B := rfl
  cases t with
  | leaf _ _ _ _ => exact ht.elim
  | zero =>
    rcases blt4_cases (B := B) hi with ⟨h1, hb2, hb1⟩ | ⟨h1, h2, hb2, hb1⟩ | ⟨h1, h2, hb2, hb3⟩ | ⟨h1, h2, hb2, hb3⟩
    · rw [hb2, hb1]; obtain ⟨hw, hv⟩ := hf .zero i (e4WF_zero d) h1
      refine ⟨⟨hw, e4WF_zero d, e4WF_zero d, e4WF_zero d⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp only [e4Sem, hB, show k < 2 * B by omega, hk1, ↓reduceIte, hv k hk1, e4Sem_zero]
      · simp [e4Sem, hB, show k < 2 * B by omega, show ¬(k < B) by omega, e4Sem_zero, show k ≠ i by omega]
      · simp [e4Sem, hB, show ¬(k < 2 * B) by omega, show k < 3 * B by omega, e4Sem_zero, show k ≠ i by omega]
      · simp [e4Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, e4Sem_zero, show k ≠ i by omega]
    · rw [hb2, hb1]; dsimp only []; rw [nat_sub_eq]; obtain ⟨hw, hv⟩ := hf .zero (i - B) (e4WF_zero d) (by omega)
      refine ⟨⟨e4WF_zero d, hw, e4WF_zero d, e4WF_zero d⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp [e4Sem, hB, show k < 2 * B by omega, hk1, e4Sem_zero, show k ≠ i by omega]
      · simp only [e4Sem, hB, hk2, show ¬(k < B) by omega, ↓reduceIte, hv (k - B) (by omega), e4Sem_zero]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, show k - B ≠ i - B by omega]
      · simp [e4Sem, hB, show ¬(k < 2 * B) by omega, show k < 3 * B by omega, e4Sem_zero, show k ≠ i by omega]
      · simp [e4Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, e4Sem_zero, show k ≠ i by omega]
    · rw [hb2, hb3]; dsimp only []; rw [nat_sub_eq]; obtain ⟨hw, hv⟩ := hf .zero (i - 2 * B) (e4WF_zero d) (by omega)
      refine ⟨⟨e4WF_zero d, e4WF_zero d, hw, e4WF_zero d⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp [e4Sem, hB, show k < 2 * B by omega, hk1, e4Sem_zero, show k ≠ i by omega]
      · simp [e4Sem, hB, hk2, show ¬(k < B) by omega, e4Sem_zero, show k ≠ i by omega]
      · simp only [e4Sem, hB, show ¬(k < 2 * B) by omega, hk2, ↓reduceIte, hv (k - 2 * B) (by omega), e4Sem_zero]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, show k - 2 * B ≠ i - 2 * B by omega]
      · simp [e4Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, e4Sem_zero, show k ≠ i by omega]
    · rw [hb2, hb3]; dsimp only []; rw [nat_sub_eq]; obtain ⟨hw, hv⟩ := hf .zero (i - 3 * B) (e4WF_zero d) (by omega)
      refine ⟨⟨e4WF_zero d, e4WF_zero d, e4WF_zero d, hw⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp [e4Sem, hB, show k < 2 * B by omega, hk1, e4Sem_zero, show k ≠ i by omega]
      · simp [e4Sem, hB, hk2, show ¬(k < B) by omega, e4Sem_zero, show k ≠ i by omega]
      · simp [e4Sem, hB, show ¬(k < 2 * B) by omega, hk2, e4Sem_zero, show k ≠ i by omega]
      · simp only [e4Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, ↓reduceIte, hv (k - 3 * B) (by omega), e4Sem_zero]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, show k - 3 * B ≠ i - 3 * B by omega]
  | node c0 c1 c2 c3 =>
    rcases ht with ⟨hw0, hw1, hw2, hw3⟩
    rcases blt4_cases (B := B) hi with ⟨h1, hb2, hb1⟩ | ⟨h1, h2, hb2, hb1⟩ | ⟨h1, h2, hb2, hb3⟩ | ⟨h1, h2, hb2, hb3⟩
    · rw [hb2, hb1]; obtain ⟨hw, hv⟩ := hf c0 i hw0 h1
      refine ⟨⟨hw, hw1, hw2, hw3⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp only [e4Sem, hB, show k < 2 * B by omega, hk1, ↓reduceIte, hv k hk1]
      · simp [e4Sem, hB, hk2, show ¬(k < B) by omega, show k ≠ i by omega]
      · simp [e4Sem, hB, show ¬(k < 2 * B) by omega, hk2, show k ≠ i by omega]
      · simp [e4Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, show k ≠ i by omega]
    · rw [hb2, hb1]; dsimp only []; rw [nat_sub_eq]; obtain ⟨hw, hv⟩ := hf c1 (i - B) hw1 (by omega)
      refine ⟨⟨hw0, hw, hw2, hw3⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp [e4Sem, hB, show k < 2 * B by omega, hk1, show k ≠ i by omega]
      · simp only [e4Sem, hB, hk2, show ¬(k < B) by omega, ↓reduceIte, hv (k - B) (by omega)]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, show k - B ≠ i - B by omega]
      · simp [e4Sem, hB, show ¬(k < 2 * B) by omega, hk2, show k ≠ i by omega]
      · simp [e4Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, show k ≠ i by omega]
    · rw [hb2, hb3]; dsimp only []; rw [nat_sub_eq]; obtain ⟨hw, hv⟩ := hf c2 (i - 2 * B) hw2 (by omega)
      refine ⟨⟨hw0, hw1, hw, hw3⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp [e4Sem, hB, show k < 2 * B by omega, hk1, show k ≠ i by omega]
      · simp [e4Sem, hB, hk2, show ¬(k < B) by omega, show k ≠ i by omega]
      · simp only [e4Sem, hB, show ¬(k < 2 * B) by omega, hk2, ↓reduceIte, hv (k - 2 * B) (by omega)]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, show k - 2 * B ≠ i - 2 * B by omega]
      · simp [e4Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, show k ≠ i by omega]
    · rw [hb2, hb3]; dsimp only []; rw [nat_sub_eq]; obtain ⟨hw, hv⟩ := hf c3 (i - 3 * B) hw3 (by omega)
      refine ⟨⟨hw0, hw1, hw2, hw⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp [e4Sem, hB, show k < 2 * B by omega, hk1, show k ≠ i by omega]
      · simp [e4Sem, hB, hk2, show ¬(k < B) by omega, show k ≠ i by omega]
      · simp [e4Sem, hB, show ¬(k < 2 * B) by omega, hk2, show k ≠ i by omega]
      · simp only [e4Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, ↓reduceIte, hv (k - 3 * B) (by omega)]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, show k - 3 * B ≠ i - 3 * B by omega]

private lemma e4Add1_spec (t : E4Tree) (i pP pM dP dM : Nat) (ht : t.WF 1) (hi : i < 4) :
    (e4Add1 t i pP pM dP dM).WF 1 ∧
    ∀ k < 4, e4Sem 1 (e4Add1 t i pP pM dP dM) k =
      if k = i then ((e4Sem 1 t k).1 + ((pP : Int) - (pM : Int)), (e4Sem 1 t k).2 + ((dP : Int) - (dM : Int)))
      else e4Sem 1 t k := by
  have h := e4Add_step_spec (d := 0) (f := fun t _ => e4Add0 t pP pM dP dM) (pP := pP) (pM := pM) (dP := dP) (dM := dM)
    (fun t j ht0 hj => by
      obtain ⟨hw, hv⟩ := e4Add0_spec t pP pM dP dM ht0
      refine ⟨hw, fun k hk => ?_⟩
      have hj0 : j = 0 := by omega
      have hk0 : k = 0 := by omega
      subst hj0; subst hk0; simpa using hv 0 (by decide))
    t i ht hi
  simpa [e4Add1] using h

private lemma e4Add2_spec (t : E4Tree) (i pP pM dP dM : Nat) (ht : t.WF 2) (hi : i < 16) :
    (e4Add2 t i pP pM dP dM).WF 2 ∧
    ∀ k < 16, e4Sem 2 (e4Add2 t i pP pM dP dM) k =
      if k = i then ((e4Sem 2 t k).1 + ((pP : Int) - (pM : Int)), (e4Sem 2 t k).2 + ((dP : Int) - (dM : Int)))
      else e4Sem 2 t k :=
  e4Add_step_spec (d := 1) (f := fun t i => e4Add1 t i pP pM dP dM)
    (fun t i ht1 hi1 => e4Add1_spec t i pP pM dP dM ht1 hi1) t i ht hi

private lemma e4Add3_spec (t : E4Tree) (i pP pM dP dM : Nat) (ht : t.WF 3) (hi : i < 64) :
    (e4Add3 t i pP pM dP dM).WF 3 ∧
    ∀ k < 64, e4Sem 3 (e4Add3 t i pP pM dP dM) k =
      if k = i then ((e4Sem 3 t k).1 + ((pP : Int) - (pM : Int)), (e4Sem 3 t k).2 + ((dP : Int) - (dM : Int)))
      else e4Sem 3 t k :=
  e4Add_step_spec (d := 2) (f := fun t i => e4Add2 t i pP pM dP dM)
    (fun t i ht2 hi2 => e4Add2_spec t i pP pM dP dM ht2 hi2) t i ht hi

private lemma e4Add4_spec (t : E4Tree) (i pP pM dP dM : Nat) (ht : t.WF 4) (hi : i < 256) :
    (e4Add4 t i pP pM dP dM).WF 4 ∧
    ∀ k < 256, e4Sem 4 (e4Add4 t i pP pM dP dM) k =
      if k = i then ((e4Sem 4 t k).1 + ((pP : Int) - (pM : Int)), (e4Sem 4 t k).2 + ((dP : Int) - (dM : Int)))
      else e4Sem 4 t k :=
  e4Add_step_spec (d := 3) (f := fun t i => e4Add3 t i pP pM dP dM)
    (fun t i ht3 hi3 => e4Add3_spec t i pP pM dP dM ht3 hi3) t i ht hi

private lemma e4Get0_spec (t : E4Tree) (k : Nat) :
    (((e4Get0 t).1 : Int) - ((e4Get0 t).2.1 : Int), ((e4Get0 t).2.2.1 : Int) - ((e4Get0 t).2.2.2 : Int)) = e4Sem 0 t k := by
  cases t <;> simp [e4Get0, e4Sem]

private lemma e4Get_step_spec {d : Nat} {g : E4Tree → Nat → Nat × Nat × Nat × Nat}
    (hg : ∀ t i, i < 4 ^ d →
      (((g t i).1 : Int) - ((g t i).2.1 : Int), ((g t i).2.2.1 : Int) - ((g t i).2.2.2 : Int)) = e4Sem d t i)
    (t : E4Tree) (i : Nat) (hi : i < 4 * 4 ^ d) :
    let B := 4 ^ d
    let r := match t with
      | .node c0 c1 c2 c3 =>
          match Nat.blt i (2 * B) with
          | true => match Nat.blt i B with | true => g c0 i | false => g c1 (Nat.sub i B)
          | false => match Nat.blt i (3 * B) with | true => g c2 (Nat.sub i (2 * B)) | false => g c3 (Nat.sub i (3 * B))
      | _ => (0, 0, 0, 0)
    (((r.1 : Int) - (r.2.1 : Int)), ((r.2.2.1 : Int) - (r.2.2.2 : Int))) = e4Sem (d + 1) t i := by
  dsimp only []; set B := 4 ^ d; have hB : 4 ^ d = B := rfl
  cases t with
  | zero => simp [e4Sem]
  | leaf _ _ _ _ => simp [e4Sem]
  | node c0 c1 c2 c3 =>
    rcases blt4_cases (B := B) hi with ⟨h1, hb2, hb1⟩ | ⟨h1, h2, hb2, hb1⟩ | ⟨h1, h2, hb2, hb3⟩ | ⟨h1, h2, hb2, hb3⟩
    · rw [hb2, hb1]; simp only [e4Sem, hB, h1, show i < 2 * B by omega, ↓reduceIte]; exact hg c0 i h1
    · rw [hb2, hb1, nat_sub_eq]; simp only [e4Sem, hB, h2, show ¬(i < B) by omega, ↓reduceIte]; exact hg c1 (i - B) (by omega)
    · rw [hb2, hb3, nat_sub_eq]; simp only [e4Sem, hB, h2, show ¬(i < 2 * B) by omega, ↓reduceIte]; exact hg c2 (i - 2 * B) (by omega)
    · rw [hb2, hb3, nat_sub_eq]; simp only [e4Sem, hB, show ¬(i < 2 * B) by omega, show ¬(i < 3 * B) by omega, ↓reduceIte]; exact hg c3 (i - 3 * B) (by omega)

private lemma e4Get4_spec (t : E4Tree) (i : Nat) (hi : i < 256) :
    (((e4Get4 t i).1 : Int) - ((e4Get4 t i).2.1 : Int),
     ((e4Get4 t i).2.2.1 : Int) - ((e4Get4 t i).2.2.2 : Int)) = e4Sem 4 t i := by
  have h1 : ∀ t i, i < 4 → (((e4Get1 t i).1 : Int) - ((e4Get1 t i).2.1 : Int), ((e4Get1 t i).2.2.1 : Int) - ((e4Get1 t i).2.2.2 : Int)) = e4Sem 1 t i :=
    fun t i hi => e4Get_step_spec (d := 0) (g := fun t _ => e4Get0 t) (fun t i _ => e4Get0_spec t i) t i hi
  have h2 : ∀ t i, i < 16 → (((e4Get2 t i).1 : Int) - ((e4Get2 t i).2.1 : Int), ((e4Get2 t i).2.2.1 : Int) - ((e4Get2 t i).2.2.2 : Int)) = e4Sem 2 t i :=
    fun t i hi => e4Get_step_spec (d := 1) (g := e4Get1) h1 t i hi
  have h3 : ∀ t i, i < 64 → (((e4Get3 t i).1 : Int) - ((e4Get3 t i).2.1 : Int), ((e4Get3 t i).2.2.1 : Int) - ((e4Get3 t i).2.2.2 : Int)) = e4Sem 3 t i :=
    fun t i hi => e4Get_step_spec (d := 2) (g := e4Get2) h2 t i hi
  exact e4Get_step_spec (d := 3) (g := e4Get3) h3 t i hi

/-- Unrolled depth-5 4-way margin tree (`1024` row slots, ZERO `mod`/`div`/`brecOn`!). -/
inductive M5Tree where
  | zero
  | leaf (p m : Nat)
  | node (c0 c1 c2 c3 : M5Tree)

def m5AddP0 (t : M5Tree) (v : Nat) : M5Tree := match t with | .leaf p m => .leaf (Nat.add p v) m | _ => .leaf v 0
def m5AddM0 (t : M5Tree) (v : Nat) : M5Tree := match t with | .leaf p m => .leaf p (Nat.add m v) | _ => .leaf 0 v

def m5AddP1 (t : M5Tree) (i v : Nat) : M5Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 2 with
      | true => match Nat.blt i 1 with | true => .node (m5AddP0 c0 v) c1 c2 c3 | false => .node c0 (m5AddP0 c1 v) c2 c3
      | false => match Nat.blt i 3 with | true => .node c0 c1 (m5AddP0 c2 v) c3 | false => .node c0 c1 c2 (m5AddP0 c3 v)
  | _ =>
      match Nat.blt i 2 with
      | true => match Nat.blt i 1 with | true => .node (m5AddP0 .zero v) .zero .zero .zero | false => .node .zero (m5AddP0 .zero v) .zero .zero
      | false => match Nat.blt i 3 with | true => .node .zero .zero (m5AddP0 .zero v) .zero | false => .node .zero .zero .zero (m5AddP0 .zero v)

def m5AddP2 (t : M5Tree) (i v : Nat) : M5Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 8 with
      | true => match Nat.blt i 4 with | true => .node (m5AddP1 c0 i v) c1 c2 c3 | false => .node c0 (m5AddP1 c1 (Nat.sub i 4) v) c2 c3
      | false => match Nat.blt i 12 with | true => .node c0 c1 (m5AddP1 c2 (Nat.sub i 8) v) c3 | false => .node c0 c1 c2 (m5AddP1 c3 (Nat.sub i 12) v)
  | _ =>
      match Nat.blt i 8 with
      | true => match Nat.blt i 4 with | true => .node (m5AddP1 .zero i v) .zero .zero .zero | false => .node .zero (m5AddP1 .zero (Nat.sub i 4) v) .zero .zero
      | false => match Nat.blt i 12 with | true => .node .zero .zero (m5AddP1 .zero (Nat.sub i 8) v) .zero | false => .node .zero .zero .zero (m5AddP1 .zero (Nat.sub i 12) v)

def m5AddP3 (t : M5Tree) (i v : Nat) : M5Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 32 with
      | true => match Nat.blt i 16 with | true => .node (m5AddP2 c0 i v) c1 c2 c3 | false => .node c0 (m5AddP2 c1 (Nat.sub i 16) v) c2 c3
      | false => match Nat.blt i 48 with | true => .node c0 c1 (m5AddP2 c2 (Nat.sub i 32) v) c3 | false => .node c0 c1 c2 (m5AddP2 c3 (Nat.sub i 48) v)
  | _ =>
      match Nat.blt i 32 with
      | true => match Nat.blt i 16 with | true => .node (m5AddP2 .zero i v) .zero .zero .zero | false => .node .zero (m5AddP2 .zero (Nat.sub i 16) v) .zero .zero
      | false => match Nat.blt i 48 with | true => .node .zero .zero (m5AddP2 .zero (Nat.sub i 32) v) .zero | false => .node .zero .zero .zero (m5AddP2 .zero (Nat.sub i 48) v)

def m5AddP4 (t : M5Tree) (i v : Nat) : M5Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 128 with
      | true => match Nat.blt i 64 with | true => .node (m5AddP3 c0 i v) c1 c2 c3 | false => .node c0 (m5AddP3 c1 (Nat.sub i 64) v) c2 c3
      | false => match Nat.blt i 192 with | true => .node c0 c1 (m5AddP3 c2 (Nat.sub i 128) v) c3 | false => .node c0 c1 c2 (m5AddP3 c3 (Nat.sub i 192) v)
  | _ =>
      match Nat.blt i 128 with
      | true => match Nat.blt i 64 with | true => .node (m5AddP3 .zero i v) .zero .zero .zero | false => .node .zero (m5AddP3 .zero (Nat.sub i 64) v) .zero .zero
      | false => match Nat.blt i 192 with | true => .node .zero .zero (m5AddP3 .zero (Nat.sub i 128) v) .zero | false => .node .zero .zero .zero (m5AddP3 .zero (Nat.sub i 192) v)

def m5AddP5 (t : M5Tree) (i v : Nat) : M5Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 512 with
      | true => match Nat.blt i 256 with | true => .node (m5AddP4 c0 i v) c1 c2 c3 | false => .node c0 (m5AddP4 c1 (Nat.sub i 256) v) c2 c3
      | false => match Nat.blt i 768 with | true => .node c0 c1 (m5AddP4 c2 (Nat.sub i 512) v) c3 | false => .node c0 c1 c2 (m5AddP4 c3 (Nat.sub i 768) v)
  | _ =>
      match Nat.blt i 512 with
      | true => match Nat.blt i 256 with | true => .node (m5AddP4 .zero i v) .zero .zero .zero | false => .node .zero (m5AddP4 .zero (Nat.sub i 256) v) .zero .zero
      | false => match Nat.blt i 768 with | true => .node .zero .zero (m5AddP4 .zero (Nat.sub i 512) v) .zero | false => .node .zero .zero .zero (m5AddP4 .zero (Nat.sub i 768) v)

def m5AddM1 (t : M5Tree) (i v : Nat) : M5Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 2 with
      | true => match Nat.blt i 1 with | true => .node (m5AddM0 c0 v) c1 c2 c3 | false => .node c0 (m5AddM0 c1 v) c2 c3
      | false => match Nat.blt i 3 with | true => .node c0 c1 (m5AddM0 c2 v) c3 | false => .node c0 c1 c2 (m5AddM0 c3 v)
  | _ =>
      match Nat.blt i 2 with
      | true => match Nat.blt i 1 with | true => .node (m5AddM0 .zero v) .zero .zero .zero | false => .node .zero (m5AddM0 .zero v) .zero .zero
      | false => match Nat.blt i 3 with | true => .node .zero .zero (m5AddM0 .zero v) .zero | false => .node .zero .zero .zero (m5AddM0 .zero v)

def m5AddM2 (t : M5Tree) (i v : Nat) : M5Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 8 with
      | true => match Nat.blt i 4 with | true => .node (m5AddM1 c0 i v) c1 c2 c3 | false => .node c0 (m5AddM1 c1 (Nat.sub i 4) v) c2 c3
      | false => match Nat.blt i 12 with | true => .node c0 c1 (m5AddM1 c2 (Nat.sub i 8) v) c3 | false => .node c0 c1 c2 (m5AddM1 c3 (Nat.sub i 12) v)
  | _ =>
      match Nat.blt i 8 with
      | true => match Nat.blt i 4 with | true => .node (m5AddM1 .zero i v) .zero .zero .zero | false => .node .zero (m5AddM1 .zero (Nat.sub i 4) v) .zero .zero
      | false => match Nat.blt i 12 with | true => .node .zero .zero (m5AddM1 .zero (Nat.sub i 8) v) .zero | false => .node .zero .zero .zero (m5AddM1 .zero (Nat.sub i 12) v)

def m5AddM3 (t : M5Tree) (i v : Nat) : M5Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 32 with
      | true => match Nat.blt i 16 with | true => .node (m5AddM2 c0 i v) c1 c2 c3 | false => .node c0 (m5AddM2 c1 (Nat.sub i 16) v) c2 c3
      | false => match Nat.blt i 48 with | true => .node c0 c1 (m5AddM2 c2 (Nat.sub i 32) v) c3 | false => .node c0 c1 c2 (m5AddM2 c3 (Nat.sub i 48) v)
  | _ =>
      match Nat.blt i 32 with
      | true => match Nat.blt i 16 with | true => .node (m5AddM2 .zero i v) .zero .zero .zero | false => .node .zero (m5AddM2 .zero (Nat.sub i 16) v) .zero .zero
      | false => match Nat.blt i 48 with | true => .node .zero .zero (m5AddM2 .zero (Nat.sub i 32) v) .zero | false => .node .zero .zero .zero (m5AddM2 .zero (Nat.sub i 48) v)

def m5AddM4 (t : M5Tree) (i v : Nat) : M5Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 128 with
      | true => match Nat.blt i 64 with | true => .node (m5AddM3 c0 i v) c1 c2 c3 | false => .node c0 (m5AddM3 c1 (Nat.sub i 64) v) c2 c3
      | false => match Nat.blt i 192 with | true => .node c0 c1 (m5AddM3 c2 (Nat.sub i 128) v) c3 | false => .node c0 c1 c2 (m5AddM3 c3 (Nat.sub i 192) v)
  | _ =>
      match Nat.blt i 128 with
      | true => match Nat.blt i 64 with | true => .node (m5AddM3 .zero i v) .zero .zero .zero | false => .node .zero (m5AddM3 .zero (Nat.sub i 64) v) .zero .zero
      | false => match Nat.blt i 192 with | true => .node .zero .zero (m5AddM3 .zero (Nat.sub i 128) v) .zero | false => .node .zero .zero .zero (m5AddM3 .zero (Nat.sub i 192) v)

def m5AddM5 (t : M5Tree) (i v : Nat) : M5Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 512 with
      | true => match Nat.blt i 256 with | true => .node (m5AddM4 c0 i v) c1 c2 c3 | false => .node c0 (m5AddM4 c1 (Nat.sub i 256) v) c2 c3
      | false => match Nat.blt i 768 with | true => .node c0 c1 (m5AddM4 c2 (Nat.sub i 512) v) c3 | false => .node c0 c1 c2 (m5AddM4 c3 (Nat.sub i 768) v)
  | _ =>
      match Nat.blt i 512 with
      | true => match Nat.blt i 256 with | true => .node (m5AddM4 .zero i v) .zero .zero .zero | false => .node .zero (m5AddM4 .zero (Nat.sub i 256) v) .zero .zero
      | false => match Nat.blt i 768 with | true => .node .zero .zero (m5AddM4 .zero (Nat.sub i 512) v) .zero | false => .node .zero .zero .zero (m5AddM4 .zero (Nat.sub i 768) v)

def m5AllGe0 : M5Tree → Bool | .leaf p m => Nat.ble m p | _ => true
def m5AllGe1 : M5Tree → Bool | .node a b c d => m5AllGe0 a && m5AllGe0 b && m5AllGe0 c && m5AllGe0 d | _ => true
def m5AllGe2 : M5Tree → Bool | .node a b c d => m5AllGe1 a && m5AllGe1 b && m5AllGe1 c && m5AllGe1 d | _ => true
def m5AllGe3 : M5Tree → Bool | .node a b c d => m5AllGe2 a && m5AllGe2 b && m5AllGe2 c && m5AllGe2 d | _ => true
def m5AllGe4 : M5Tree → Bool | .node a b c d => m5AllGe3 a && m5AllGe3 b && m5AllGe3 c && m5AllGe3 d | _ => true
def m5AllGe5 : M5Tree → Bool | .node a b c d => m5AllGe4 a && m5AllGe4 b && m5AllGe4 c && m5AllGe4 d | _ => true

private def M5Tree.WF (d : Nat) (t : M5Tree) : Prop :=
  match t, d with
  | .zero, _ => True
  | .leaf _ _, 0 => True
  | .leaf _ _, _ + 1 => False
  | .node _ _ _ _, 0 => False
  | .node c0 c1 c2 c3, d + 1 => c0.WF d ∧ c1.WF d ∧ c2.WF d ∧ c3.WF d

private def m5Sem (d : Nat) (t : M5Tree) (i : Nat) : Int :=
  match t, d with
  | .zero, _ => 0
  | .leaf p m, 0 => (p : Int) - (m : Int)
  | .leaf _ _, _ + 1 => 0
  | .node _ _ _ _, 0 => 0
  | .node c0 c1 c2 c3, d + 1 =>
      let B := 4 ^ d
      if i < 2 * B then if i < B then m5Sem d c0 i else m5Sem d c1 (i - B)
      else if i < 3 * B then m5Sem d c2 (i - 2 * B) else m5Sem d c3 (i - 3 * B)

private abbrev m5Val (t : M5Tree) (r : Nat) : Int := m5Sem 5 t r
private lemma m5Sem_zero (d k : Nat) : m5Sem d .zero k = 0 := by unfold m5Sem; rfl
private lemma m5WF_zero (d : Nat) : M5Tree.WF d .zero := by unfold M5Tree.WF; trivial

private lemma m5Add_step_spec {d : Nat} {f : M5Tree → Nat → M5Tree} {delta : Int}
    (hf : ∀ t i, t.WF d → i < 4 ^ d →
      (f t i).WF d ∧ ∀ k < 4 ^ d, m5Sem d (f t i) k = if k = i then m5Sem d t k + delta else m5Sem d t k)
    (t : M5Tree) (i : Nat) :
    t.WF (d + 1) → i < 4 * 4 ^ d →
    let B := 4 ^ d
    let res := match t with
      | .node c0 c1 c2 c3 =>
          match Nat.blt i (2 * B) with
          | true => match Nat.blt i B with | true => M5Tree.node (f c0 i) c1 c2 c3 | false => M5Tree.node c0 (f c1 (Nat.sub i B)) c2 c3
          | false => match Nat.blt i (3 * B) with | true => M5Tree.node c0 c1 (f c2 (Nat.sub i (2 * B))) c3 | false => M5Tree.node c0 c1 c2 (f c3 (Nat.sub i (3 * B)))
      | _ =>
          match Nat.blt i (2 * B) with
          | true => match Nat.blt i B with | true => M5Tree.node (f .zero i) .zero .zero .zero | false => M5Tree.node .zero (f .zero (Nat.sub i B)) .zero .zero
          | false => match Nat.blt i (3 * B) with | true => M5Tree.node .zero .zero (f .zero (Nat.sub i (2 * B))) .zero | false => M5Tree.node .zero .zero .zero (f .zero (Nat.sub i (3 * B)))
    res.WF (d + 1) ∧ ∀ k < 4 * 4 ^ d, m5Sem (d + 1) res k = if k = i then m5Sem (d + 1) t k + delta else m5Sem (d + 1) t k := by
  intro ht hi
  dsimp only []; set B := 4 ^ d; have hB : 4 ^ d = B := rfl
  cases t with
  | leaf _ _ => exact ht.elim
  | zero =>
    rcases blt4_cases (B := B) hi with ⟨h1, hb2, hb1⟩ | ⟨h1, h2, hb2, hb1⟩ | ⟨h1, h2, hb2, hb3⟩ | ⟨h1, h2, hb2, hb3⟩
    · rw [hb2, hb1]; obtain ⟨hw, hv⟩ := hf .zero i (m5WF_zero d) h1
      refine ⟨⟨hw, m5WF_zero d, m5WF_zero d, m5WF_zero d⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp only [m5Sem, hB, show k < 2 * B by omega, hk1, ↓reduceIte, hv k hk1, m5Sem_zero]
      · simp [m5Sem, hB, hk2, show ¬(k < B) by omega, m5Sem_zero, show k ≠ i by omega]
      · simp [m5Sem, hB, show ¬(k < 2 * B) by omega, hk2, m5Sem_zero, show k ≠ i by omega]
      · simp [m5Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, m5Sem_zero, show k ≠ i by omega]
    · rw [hb2, hb1]; dsimp only []; rw [nat_sub_eq]; obtain ⟨hw, hv⟩ := hf .zero (i - B) (m5WF_zero d) (by omega)
      refine ⟨⟨m5WF_zero d, hw, m5WF_zero d, m5WF_zero d⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp [m5Sem, hB, show k < 2 * B by omega, hk1, m5Sem_zero, show k ≠ i by omega]
      · simp only [m5Sem, hB, hk2, show ¬(k < B) by omega, ↓reduceIte, hv (k - B) (by omega), m5Sem_zero]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, show k - B ≠ i - B by omega]
      · simp [m5Sem, hB, show ¬(k < 2 * B) by omega, hk2, m5Sem_zero, show k ≠ i by omega]
      · simp [m5Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, m5Sem_zero, show k ≠ i by omega]
    · rw [hb2, hb3]; dsimp only []; rw [nat_sub_eq]; obtain ⟨hw, hv⟩ := hf .zero (i - 2 * B) (m5WF_zero d) (by omega)
      refine ⟨⟨m5WF_zero d, m5WF_zero d, hw, m5WF_zero d⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp [m5Sem, hB, show k < 2 * B by omega, hk1, m5Sem_zero, show k ≠ i by omega]
      · simp [m5Sem, hB, hk2, show ¬(k < B) by omega, m5Sem_zero, show k ≠ i by omega]
      · simp only [m5Sem, hB, show ¬(k < 2 * B) by omega, hk2, ↓reduceIte, hv (k - 2 * B) (by omega), m5Sem_zero]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, show k - 2 * B ≠ i - 2 * B by omega]
      · simp [m5Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, m5Sem_zero, show k ≠ i by omega]
    · rw [hb2, hb3]; dsimp only []; rw [nat_sub_eq]; obtain ⟨hw, hv⟩ := hf .zero (i - 3 * B) (m5WF_zero d) (by omega)
      refine ⟨⟨m5WF_zero d, m5WF_zero d, m5WF_zero d, hw⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp [m5Sem, hB, show k < 2 * B by omega, hk1, m5Sem_zero, show k ≠ i by omega]
      · simp [m5Sem, hB, hk2, show ¬(k < B) by omega, m5Sem_zero, show k ≠ i by omega]
      · simp [m5Sem, hB, show ¬(k < 2 * B) by omega, hk2, m5Sem_zero, show k ≠ i by omega]
      · simp only [m5Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, ↓reduceIte, hv (k - 3 * B) (by omega), m5Sem_zero]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, show k - 3 * B ≠ i - 3 * B by omega]
  | node c0 c1 c2 c3 =>
    rcases ht with ⟨hw0, hw1, hw2, hw3⟩
    rcases blt4_cases (B := B) hi with ⟨h1, hb2, hb1⟩ | ⟨h1, h2, hb2, hb1⟩ | ⟨h1, h2, hb2, hb3⟩ | ⟨h1, h2, hb2, hb3⟩
    · rw [hb2, hb1]; obtain ⟨hw, hv⟩ := hf c0 i hw0 h1
      refine ⟨⟨hw, hw1, hw2, hw3⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp only [m5Sem, hB, show k < 2 * B by omega, hk1, ↓reduceIte, hv k hk1]
      · simp [m5Sem, hB, hk2, show ¬(k < B) by omega, show k ≠ i by omega]
      · simp [m5Sem, hB, show ¬(k < 2 * B) by omega, hk2, show k ≠ i by omega]
      · simp [m5Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, show k ≠ i by omega]
    · rw [hb2, hb1]; dsimp only []; rw [nat_sub_eq]; obtain ⟨hw, hv⟩ := hf c1 (i - B) hw1 (by omega)
      refine ⟨⟨hw0, hw, hw2, hw3⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp [m5Sem, hB, show k < 2 * B by omega, hk1, show k ≠ i by omega]
      · simp only [m5Sem, hB, hk2, show ¬(k < B) by omega, ↓reduceIte, hv (k - B) (by omega)]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, show k - B ≠ i - B by omega]
      · simp [m5Sem, hB, show ¬(k < 2 * B) by omega, hk2, show k ≠ i by omega]
      · simp [m5Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, show k ≠ i by omega]
    · rw [hb2, hb3]; dsimp only []; rw [nat_sub_eq]; obtain ⟨hw, hv⟩ := hf c2 (i - 2 * B) hw2 (by omega)
      refine ⟨⟨hw0, hw1, hw, hw3⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp [m5Sem, hB, show k < 2 * B by omega, hk1, show k ≠ i by omega]
      · simp [m5Sem, hB, hk2, show ¬(k < B) by omega, show k ≠ i by omega]
      · simp only [m5Sem, hB, show ¬(k < 2 * B) by omega, hk2, ↓reduceIte, hv (k - 2 * B) (by omega)]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, show k - 2 * B ≠ i - 2 * B by omega]
      · simp [m5Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, show k ≠ i by omega]
    · rw [hb2, hb3]; dsimp only []; rw [nat_sub_eq]; obtain ⟨hw, hv⟩ := hf c3 (i - 3 * B) hw3 (by omega)
      refine ⟨⟨hw0, hw1, hw2, hw⟩, fun k hk => ?_⟩
      rcases blt4_cases (B := B) hk with ⟨hk1, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩ | ⟨hk1, hk2, _, _⟩
      · simp [m5Sem, hB, show k < 2 * B by omega, hk1, show k ≠ i by omega]
      · simp [m5Sem, hB, hk2, show ¬(k < B) by omega, show k ≠ i by omega]
      · simp [m5Sem, hB, show ¬(k < 2 * B) by omega, hk2, show k ≠ i by omega]
      · simp only [m5Sem, hB, show ¬(k < 2 * B) by omega, show ¬(k < 3 * B) by omega, ↓reduceIte, hv (k - 3 * B) (by omega)]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, show k - 3 * B ≠ i - 3 * B by omega]

private lemma m5AddP5_spec (t : M5Tree) (i v : Nat) (ht : t.WF 5) (hi : i < 1024) :
    (m5AddP5 t i v).WF 5 ∧ ∀ k < 1024, m5Val (m5AddP5 t i v) k = if k = i then m5Val t k + (v : Int) else m5Val t k := by
  have h0 : ∀ t i, t.WF 0 → i < 1 → (m5AddP0 t v).WF 0 ∧ ∀ k < 1, m5Sem 0 (m5AddP0 t v) k = if k = i then m5Sem 0 t k + (v : Int) else m5Sem 0 t k := fun t i ht0 hi0 => by
    cases t with
    | zero => exact ⟨trivial, fun k hk => by simp [show k = i by omega, m5AddP0, m5Sem]⟩
    | leaf p m => exact ⟨trivial, fun k hk => by simp [show k = i by omega, m5AddP0, m5Sem, nat_add_eq]; omega⟩
    | node _ _ _ _ => exact ht0.elim
  have h1 : ∀ t i, t.WF 1 → i < 4 → (m5AddP1 t i v).WF 1 ∧ ∀ k < 4, m5Sem 1 (m5AddP1 t i v) k = if k = i then m5Sem 1 t k + (v : Int) else m5Sem 1 t k :=
    fun t i ht1 hi1 => by simpa [m5AddP1] using m5Add_step_spec (d := 0) (f := fun t _ => m5AddP0 t v) h0 t i ht1 hi1
  have h2 : ∀ t i, t.WF 2 → i < 16 → (m5AddP2 t i v).WF 2 ∧ ∀ k < 16, m5Sem 2 (m5AddP2 t i v) k = if k = i then m5Sem 2 t k + (v : Int) else m5Sem 2 t k :=
    fun t i ht2 hi2 => m5Add_step_spec (d := 1) (f := fun t i => m5AddP1 t i v) h1 t i ht2 hi2
  have h3 : ∀ t i, t.WF 3 → i < 64 → (m5AddP3 t i v).WF 3 ∧ ∀ k < 64, m5Sem 3 (m5AddP3 t i v) k = if k = i then m5Sem 3 t k + (v : Int) else m5Sem 3 t k :=
    fun t i ht3 hi3 => m5Add_step_spec (d := 2) (f := fun t i => m5AddP2 t i v) h2 t i ht3 hi3
  have h4 : ∀ t i, t.WF 4 → i < 256 → (m5AddP4 t i v).WF 4 ∧ ∀ k < 256, m5Sem 4 (m5AddP4 t i v) k = if k = i then m5Sem 4 t k + (v : Int) else m5Sem 4 t k :=
    fun t i ht4 hi4 => m5Add_step_spec (d := 3) (f := fun t i => m5AddP3 t i v) h3 t i ht4 hi4
  exact m5Add_step_spec (d := 4) (f := fun t i => m5AddP4 t i v) h4 t i ht hi

private lemma m5AddM5_spec (t : M5Tree) (i v : Nat) (ht : t.WF 5) (hi : i < 1024) :
    (m5AddM5 t i v).WF 5 ∧ ∀ k < 1024, m5Val (m5AddM5 t i v) k = if k = i then m5Val t k - (v : Int) else m5Val t k := by
  have h0 : ∀ t i, t.WF 0 → i < 1 → (m5AddM0 t v).WF 0 ∧ ∀ k < 1, m5Sem 0 (m5AddM0 t v) k = if k = i then m5Sem 0 t k + (-(v : Int)) else m5Sem 0 t k := fun t i ht0 hi0 => by
    cases t with
    | zero => exact ⟨trivial, fun k hk => by simp [show k = i by omega, m5AddM0, m5Sem]⟩
    | leaf p m => exact ⟨trivial, fun k hk => by simp [show k = i by omega, m5AddM0, m5Sem, nat_add_eq]; omega⟩
    | node _ _ _ _ => exact ht0.elim
  have h1 : ∀ t i, t.WF 1 → i < 4 → (m5AddM1 t i v).WF 1 ∧ ∀ k < 4, m5Sem 1 (m5AddM1 t i v) k = if k = i then m5Sem 1 t k + (-(v : Int)) else m5Sem 1 t k :=
    fun t i ht1 hi1 => by simpa [m5AddM1] using m5Add_step_spec (d := 0) (f := fun t _ => m5AddM0 t v) h0 t i ht1 hi1
  have h2 : ∀ t i, t.WF 2 → i < 16 → (m5AddM2 t i v).WF 2 ∧ ∀ k < 16, m5Sem 2 (m5AddM2 t i v) k = if k = i then m5Sem 2 t k + (-(v : Int)) else m5Sem 2 t k :=
    fun t i ht2 hi2 => m5Add_step_spec (d := 1) (f := fun t i => m5AddM1 t i v) h1 t i ht2 hi2
  have h3 : ∀ t i, t.WF 3 → i < 64 → (m5AddM3 t i v).WF 3 ∧ ∀ k < 64, m5Sem 3 (m5AddM3 t i v) k = if k = i then m5Sem 3 t k + (-(v : Int)) else m5Sem 3 t k :=
    fun t i ht3 hi3 => m5Add_step_spec (d := 2) (f := fun t i => m5AddM2 t i v) h2 t i ht3 hi3
  have h4 : ∀ t i, t.WF 4 → i < 256 → (m5AddM4 t i v).WF 4 ∧ ∀ k < 256, m5Sem 4 (m5AddM4 t i v) k = if k = i then m5Sem 4 t k + (-(v : Int)) else m5Sem 4 t k :=
    fun t i ht4 hi4 => m5Add_step_spec (d := 3) (f := fun t i => m5AddM3 t i v) h3 t i ht4 hi4
  have h5 : (m5AddM5 t i v).WF 5 ∧ ∀ k < 1024, m5Val (m5AddM5 t i v) k = if k = i then m5Val t k + (-(v : Int)) else m5Val t k :=
    m5Add_step_spec (d := 4) (f := fun t i => m5AddM4 t i v) h4 t i ht hi
  refine ⟨h5.1, fun k hk => ?_⟩
  rw [h5.2 k hk]; split_ifs <;> omega

private lemma m5AllGe_step_sound {d : Nat} {g : M5Tree → Bool}
    (hg : ∀ t, g t = true → ∀ k, 0 ≤ m5Sem d t k) (t : M5Tree)
    (h : (match t with | .node c0 c1 c2 c3 => g c0 && g c1 && g c2 && g c3 | _ => true) = true) (k : Nat) :
    0 ≤ m5Sem (d + 1) t k := by
  cases t with
  | zero => exact le_refl 0
  | leaf _ _ => exact le_refl 0
  | node c0 c1 c2 c3 =>
    simp only [Bool.and_eq_true] at h
    simp only [m5Sem]; split_ifs
    · exact hg c0 h.1.1.1 k
    · exact hg c1 h.1.1.2 (k - 4 ^ d)
    · exact hg c2 h.1.2 (k - 2 * 4 ^ d)
    · exact hg c3 h.2 (k - 3 * 4 ^ d)

private lemma m5AllGe5_sound (t : M5Tree) (h : m5AllGe5 t = true) (k : Nat) : 0 ≤ m5Val t k := by
  have h0 : ∀ t, m5AllGe0 t = true → ∀ k, 0 ≤ m5Sem 0 t k := fun t ht k => by
    cases t with
    | zero => exact le_refl 0
    | leaf p m => have := Nat.le_of_ble_eq_true ht; simp [m5Sem]; omega
    | node _ _ _ _ => exact le_refl 0
  have h1 : ∀ t, m5AllGe1 t = true → ∀ k, 0 ≤ m5Sem 1 t k := fun t ht => m5AllGe_step_sound h0 t ht
  have h2 : ∀ t, m5AllGe2 t = true → ∀ k, 0 ≤ m5Sem 2 t k := fun t ht => m5AllGe_step_sound h1 t ht
  have h3 : ∀ t, m5AllGe3 t = true → ∀ k, 0 ≤ m5Sem 3 t k := fun t ht => m5AllGe_step_sound h2 t ht
  have h4 : ∀ t, m5AllGe4 t = true → ∀ k, 0 ≤ m5Sem 4 t k := fun t ht => m5AllGe_step_sound h3 t ht
  exact m5AllGe_step_sound h4 t h k

/-! ## Section 2: `PolyProfile`, `PolyRow`, Unrolled `Row4Tree` (1024), and `E4Tree` Accumulation -/

/-- General `SlideDual` log-GSO polytope (supports `StdSD` & `FullSD`, `s ≤ 255`). -/
structure PolyProfile (s β₁ pbCap lllNat slackNat u0Max24 : Nat)
    (lnGb lnClamp : Nat → Nat) (isFullSD : Bool) (u : Nat → ℝ) : Prop where
  hβ      : 2 ≤ β₁
  hpb_lo  : β₁ < pbCap
  hpb_hi  : pbCap ≤ 2 * β₁ - 1
  hs_lo   : β₁ < s
  hs_hi   : s ≤ 2 * β₁
  hs255   : s ≤ 255
  hu0_lo  : -u 0 ≤ (20000 : ℝ) / 16777216
  hu0_hi  : u 0 ≤ (u0Max24 : ℝ) / 16777216
  hlll    : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216
  htrim   : u (s - 1) - u 0 ≤ 0
  hprimal : ∀ a L,
    (if isFullSD then a < s - 1 ∧ 2 ≤ L ∧ L ≤ β₁ ∧ a + L ≤ s
     else (a = 0 ∧ 2 ≤ L ∧ L ≤ β₁) ∨ (a = β₁ - 1 ∧ 2 ≤ L ∧ a + L ≤ min pbCap s)) →
    ((L - 1 : Nat) : ℝ) * u a - (∑ j ∈ Finset.Ico (a + 1) (a + L), u j) ≤
      ((L * (lnGb L + slackNat) : Nat) : ℝ) / 16777216
  hdual   : ∀ ap i,
    (if isFullSD then ap < i ∧ i < s ∧ i + 1 - ap ≤ β₁
     else (1 ≤ ap ∧ ap < i ∧ i ≤ β₁) ∨ (β₁ ≤ ap ∧ ap < i ∧ i < s)) →
    let L := i + 1 - ap
    (∑ j ∈ Finset.Ico ap i, u j) - ((L - 1 : Nat) : ℝ) * u i ≤
      ((L * (lnGb L + slackNat) : Nat) : ℝ) / 16777216
  hcl     : ∀ m, 2 ≤ m → m ≤ s →
    -(∑ j ∈ Finset.Ico 0 m, u j) ≤ ((m * lnClamp m : Nat) : ℝ) / 16777216

/-- Elementary constraint row identifier (`.lll` handled implicitly by `O(nnz)` telescoping!). -/
inductive PolyRow where
  | u0Lo
  | u0Hi
  | lll (j : Nat)
  | trim
  | primal (a L : Nat)
  | dual (ap i : Nat)
  | clamp (m : Nat)
  | cutLe (idx : Nat)
  | cutGe (idx : Nat)

/-- Unrolled depth-5 4-way lookup table for validated `(PolyRow, rhsP, rhsM)` (`1024` rows). -/
inductive Row4Tree where
  | empty
  | leaf (row : PolyRow) (rhsP rhsM : Nat)
  | node (c0 c1 c2 c3 : Row4Tree)

def r5Set0 (_ : Row4Tree) (row : PolyRow) (rP rM : Nat) : Row4Tree := .leaf row rP rM
def r5Set1 (t : Row4Tree) (i : Nat) (row : PolyRow) (rP rM : Nat) : Row4Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 2 with
      | true => match Nat.blt i 1 with | true => .node (r5Set0 c0 row rP rM) c1 c2 c3 | false => .node c0 (r5Set0 c1 row rP rM) c2 c3
      | false => match Nat.blt i 3 with | true => .node c0 c1 (r5Set0 c2 row rP rM) c3 | false => .node c0 c1 c2 (r5Set0 c3 row rP rM)
  | _ =>
      match Nat.blt i 2 with
      | true => match Nat.blt i 1 with | true => .node (r5Set0 .empty row rP rM) .empty .empty .empty | false => .node .empty (r5Set0 .empty row rP rM) .empty .empty
      | false => match Nat.blt i 3 with | true => .node .empty .empty (r5Set0 .empty row rP rM) .empty | false => .node .empty .empty .empty (r5Set0 .empty row rP rM)

def r5Set2 (t : Row4Tree) (i : Nat) (row : PolyRow) (rP rM : Nat) : Row4Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 8 with
      | true => match Nat.blt i 4 with | true => .node (r5Set1 c0 i row rP rM) c1 c2 c3 | false => .node c0 (r5Set1 c1 (Nat.sub i 4) row rP rM) c2 c3
      | false => match Nat.blt i 12 with | true => .node c0 c1 (r5Set1 c2 (Nat.sub i 8) row rP rM) c3 | false => .node c0 c1 c2 (r5Set1 c3 (Nat.sub i 12) row rP rM)
  | _ =>
      match Nat.blt i 8 with
      | true => match Nat.blt i 4 with | true => .node (r5Set1 .empty i row rP rM) .empty .empty .empty | false => .node .empty (r5Set1 .empty (Nat.sub i 4) row rP rM) .empty .empty
      | false => match Nat.blt i 12 with | true => .node .empty .empty (r5Set1 .empty (Nat.sub i 8) row rP rM) .empty | false => .node .empty .empty .empty (r5Set1 .empty (Nat.sub i 12) row rP rM)

def r5Set3 (t : Row4Tree) (i : Nat) (row : PolyRow) (rP rM : Nat) : Row4Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 32 with
      | true => match Nat.blt i 16 with | true => .node (r5Set2 c0 i row rP rM) c1 c2 c3 | false => .node c0 (r5Set2 c1 (Nat.sub i 16) row rP rM) c2 c3
      | false => match Nat.blt i 48 with | true => .node c0 c1 (r5Set2 c2 (Nat.sub i 32) row rP rM) c3 | false => .node c0 c1 c2 (r5Set2 c3 (Nat.sub i 48) row rP rM)
  | _ =>
      match Nat.blt i 32 with
      | true => match Nat.blt i 16 with | true => .node (r5Set2 .empty i row rP rM) .empty .empty .empty | false => .node .empty (r5Set2 .empty (Nat.sub i 16) row rP rM) .empty .empty
      | false => match Nat.blt i 48 with | true => .node .empty .empty (r5Set2 .empty (Nat.sub i 32) row rP rM) .empty | false => .node .empty .empty .empty (r5Set2 .empty (Nat.sub i 48) row rP rM)

def r5Set4 (t : Row4Tree) (i : Nat) (row : PolyRow) (rP rM : Nat) : Row4Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 128 with
      | true => match Nat.blt i 64 with | true => .node (r5Set3 c0 i row rP rM) c1 c2 c3 | false => .node c0 (r5Set3 c1 (Nat.sub i 64) row rP rM) c2 c3
      | false => match Nat.blt i 192 with | true => .node c0 c1 (r5Set3 c2 (Nat.sub i 128) row rP rM) c3 | false => .node c0 c1 c2 (r5Set3 c3 (Nat.sub i 192) row rP rM)
  | _ =>
      match Nat.blt i 128 with
      | true => match Nat.blt i 64 with | true => .node (r5Set3 .empty i row rP rM) .empty .empty .empty | false => .node .empty (r5Set3 .empty (Nat.sub i 64) row rP rM) .empty .empty
      | false => match Nat.blt i 192 with | true => .node .empty .empty (r5Set3 .empty (Nat.sub i 128) row rP rM) .empty | false => .node .empty .empty .empty (r5Set3 .empty (Nat.sub i 192) row rP rM)

def r5Set5 (t : Row4Tree) (i : Nat) (row : PolyRow) (rP rM : Nat) : Row4Tree :=
  match t with
  | .node c0 c1 c2 c3 =>
      match Nat.blt i 512 with
      | true => match Nat.blt i 256 with | true => .node (r5Set4 c0 i row rP rM) c1 c2 c3 | false => .node c0 (r5Set4 c1 (Nat.sub i 256) row rP rM) c2 c3
      | false => match Nat.blt i 768 with | true => .node c0 c1 (r5Set4 c2 (Nat.sub i 512) row rP rM) c3 | false => .node c0 c1 c2 (r5Set4 c3 (Nat.sub i 768) row rP rM)
  | _ =>
      match Nat.blt i 512 with
      | true => match Nat.blt i 256 with | true => .node (r5Set4 .empty i row rP rM) .empty .empty .empty | false => .node .empty (r5Set4 .empty (Nat.sub i 256) row rP rM) .empty .empty
      | false => match Nat.blt i 768 with | true => .node .empty .empty (r5Set4 .empty (Nat.sub i 512) row rP rM) .empty | false => .node .empty .empty .empty (r5Set4 .empty (Nat.sub i 768) row rP rM)

def r5Get0 : Row4Tree → Option (PolyRow × Nat × Nat) | .leaf row rP rM => some (row, rP, rM) | _ => none
def r5Get1 (t : Row4Tree) (i : Nat) : Option (PolyRow × Nat × Nat) :=
  match t with
  | .node c0 c1 c2 c3 => match Nat.blt i 2 with | true => (match Nat.blt i 1 with | true => r5Get0 c0 | false => r5Get0 c1) | false => (match Nat.blt i 3 with | true => r5Get0 c2 | false => r5Get0 c3)
  | _ => none
def r5Get2 (t : Row4Tree) (i : Nat) : Option (PolyRow × Nat × Nat) :=
  match t with
  | .node c0 c1 c2 c3 => match Nat.blt i 8 with | true => (match Nat.blt i 4 with | true => r5Get1 c0 i | false => r5Get1 c1 (Nat.sub i 4)) | false => (match Nat.blt i 12 with | true => r5Get1 c2 (Nat.sub i 8) | false => r5Get1 c3 (Nat.sub i 12))
  | _ => none
def r5Get3 (t : Row4Tree) (i : Nat) : Option (PolyRow × Nat × Nat) :=
  match t with
  | .node c0 c1 c2 c3 => match Nat.blt i 32 with | true => (match Nat.blt i 16 with | true => r5Get2 c0 i | false => r5Get2 c1 (Nat.sub i 16)) | false => (match Nat.blt i 48 with | true => r5Get2 c2 (Nat.sub i 32) | false => r5Get2 c3 (Nat.sub i 48))
  | _ => none
def r5Get4 (t : Row4Tree) (i : Nat) : Option (PolyRow × Nat × Nat) :=
  match t with
  | .node c0 c1 c2 c3 => match Nat.blt i 128 with | true => (match Nat.blt i 64 with | true => r5Get3 c0 i | false => r5Get3 c1 (Nat.sub i 64)) | false => (match Nat.blt i 192 with | true => r5Get3 c2 (Nat.sub i 128) | false => r5Get3 c3 (Nat.sub i 192))
  | _ => none
def r5Get5 (t : Row4Tree) (i : Nat) : Option (PolyRow × Nat × Nat) :=
  match t with
  | .node c0 c1 c2 c3 => match Nat.blt i 512 with | true => (match Nat.blt i 256 with | true => r5Get4 c0 i | false => r5Get4 c1 (Nat.sub i 256)) | false => (match Nat.blt i 768 with | true => r5Get4 c2 (Nat.sub i 512) | false => r5Get4 c3 (Nat.sub i 768))
  | _ => none

private def Row4Tree.AllValid (P : PolyRow × Nat × Nat → Prop) : Row4Tree → Prop
  | .empty => True
  | .leaf row rP rM => P (row, rP, rM)
  | .node c0 c1 c2 c3 => c0.AllValid P ∧ c1.AllValid P ∧ c2.AllValid P ∧ c3.AllValid P

private lemma r5Set_step_valid {P : PolyRow × Nat × Nat → Prop} {B : Nat} {f : Row4Tree → Nat → Row4Tree}
    (hf : ∀ t i, t.AllValid P → (f t i).AllValid P) (t : Row4Tree) (i : Nat) :
    t.AllValid P →
    (match t with
      | .node c0 c1 c2 c3 =>
          match Nat.blt i (2 * B) with
          | true => match Nat.blt i B with | true => Row4Tree.node (f c0 i) c1 c2 c3 | false => Row4Tree.node c0 (f c1 (Nat.sub i B)) c2 c3
          | false => match Nat.blt i (3 * B) with | true => Row4Tree.node c0 c1 (f c2 (Nat.sub i (2 * B))) c3 | false => Row4Tree.node c0 c1 c2 (f c3 (Nat.sub i (3 * B)))
      | _ =>
          match Nat.blt i (2 * B) with
          | true => match Nat.blt i B with | true => Row4Tree.node (f .empty i) .empty .empty .empty | false => Row4Tree.node .empty (f .empty (Nat.sub i B)) .empty .empty
          | false => match Nat.blt i (3 * B) with | true => Row4Tree.node .empty .empty (f .empty (Nat.sub i (2 * B))) .empty | false => Row4Tree.node .empty .empty .empty (f .empty (Nat.sub i (3 * B)))).AllValid P := by
  intro ht
  cases t with
  | node c0 c1 c2 c3 =>
    rcases ht with ⟨h0, h1, h2, h3⟩
    cases Nat.blt i (2 * B) <;> dsimp only []
    · cases Nat.blt i (3 * B) <;> exact ⟨h0, h1, by first | exact hf _ _ h2 | exact h2, by first | exact hf _ _ h3 | exact h3⟩
    · cases Nat.blt i B <;> exact ⟨by first | exact hf _ _ h0 | exact h0, by first | exact hf _ _ h1 | exact h1, h2, h3⟩
  | _ =>
    cases Nat.blt i (2 * B) <;> dsimp only []
    · cases Nat.blt i (3 * B) <;> exact ⟨trivial, trivial, by first | exact hf _ _ trivial | exact trivial, by first | exact hf _ _ trivial | exact trivial⟩
    · cases Nat.blt i B <;> exact ⟨by first | exact hf _ _ trivial | exact trivial, by first | exact hf _ _ trivial | exact trivial, trivial, trivial⟩

private lemma r5Set5_valid {P : PolyRow × Nat × Nat → Prop} (t : Row4Tree) (i : Nat) (row : PolyRow) (rP rM : Nat)
    (ht : t.AllValid P) (hp : P (row, rP, rM)) : (r5Set5 t i row rP rM).AllValid P := by
  have h0 : ∀ (t : Row4Tree) (i : Nat), t.AllValid P → (r5Set0 t row rP rM).AllValid P := fun _ _ _ => hp
  have h1 : ∀ t i, t.AllValid P → (r5Set1 t i row rP rM).AllValid P := fun t i ht => by
    simpa [r5Set1] using r5Set_step_valid (B := 1) (f := fun (t : Row4Tree) (_ : Nat) => r5Set0 t row rP rM) h0 t i ht
  have h2 : ∀ t i, t.AllValid P → (r5Set2 t i row rP rM).AllValid P := fun t i ht => r5Set_step_valid (B := 4) (f := fun t i => r5Set1 t i row rP rM) h1 t i ht
  have h3 : ∀ t i, t.AllValid P → (r5Set3 t i row rP rM).AllValid P := fun t i ht => r5Set_step_valid (B := 16) (f := fun t i => r5Set2 t i row rP rM) h2 t i ht
  have h4 : ∀ t i, t.AllValid P → (r5Set4 t i row rP rM).AllValid P := fun t i ht => r5Set_step_valid (B := 64) (f := fun t i => r5Set3 t i row rP rM) h3 t i ht
  exact r5Set_step_valid (B := 256) (f := fun t i => r5Set4 t i row rP rM) h4 t i ht

private lemma r5Get_step_valid {P : PolyRow × Nat × Nat → Prop} {B : Nat} {g : Row4Tree → Nat → Option (PolyRow × Nat × Nat)}
    (hg : ∀ t i p, t.AllValid P → g t i = some p → P p) (t : Row4Tree) (i : Nat) (p : PolyRow × Nat × Nat) :
    t.AllValid P →
    (match t with
      | .node c0 c1 c2 c3 =>
          match Nat.blt i (2 * B) with
          | true => match Nat.blt i B with | true => g c0 i | false => g c1 (Nat.sub i B)
          | false => match Nat.blt i (3 * B) with | true => g c2 (Nat.sub i (2 * B)) | false => g c3 (Nat.sub i (3 * B))
      | _ => none) = some p → P p := by
  intro ht h
  cases t with
  | node c0 c1 c2 c3 =>
    rcases ht with ⟨h0, h1, h2, h3⟩
    cases hb2 : Nat.blt i (2 * B) <;> rw [hb2] at h <;> dsimp only [] at h
    · cases hb3 : Nat.blt i (3 * B) <;> rw [hb3] at h <;> first | exact hg c2 _ _ h2 h | exact hg c3 _ _ h3 h
    · cases hb1 : Nat.blt i B <;> rw [hb1] at h <;> first | exact hg c0 _ _ h0 h | exact hg c1 _ _ h1 h
  | _ => cases h

private lemma r5Get5_valid {P : PolyRow × Nat × Nat → Prop} {t : Row4Tree} (ht : t.AllValid P)
    {k : Nat} {p : PolyRow × Nat × Nat} (h : r5Get5 t k = some p) : P p := by
  have h0 : ∀ (t : Row4Tree) (i : Nat) (p : PolyRow × Nat × Nat), t.AllValid P → r5Get0 t = some p → P p := fun t _ p ht hp => by
    cases t with | leaf _ _ _ => simp only [r5Get0, Option.some.injEq] at hp; subst hp; exact ht | _ => cases hp
  have h1 : ∀ t i p, t.AllValid P → r5Get1 t i = some p → P p := fun t i p ht hp =>
    r5Get_step_valid (B := 1) (g := fun (t : Row4Tree) (_ : Nat) => r5Get0 t) h0 t i p ht hp
  have h2 : ∀ t i p, t.AllValid P → r5Get2 t i = some p → P p := fun t i p ht hp => r5Get_step_valid (B := 4) (g := r5Get1) h1 t i p ht hp
  have h3 : ∀ t i p, t.AllValid P → r5Get3 t i = some p → P p := fun t i p ht hp => r5Get_step_valid (B := 16) (g := r5Get2) h2 t i p ht hp
  have h4 : ∀ t i p, t.AllValid P → r5Get4 t i = some p → P p := fun t i p ht hp => r5Get_step_valid (B := 64) (g := r5Get3) h3 t i p ht hp
  exact r5Get_step_valid (B := 256) (g := r5Get4) h4 t k p ht h

/-- Validate a `PolyRow` returning pure-`Nat` `(rhsP, rhsM)` representing `(rhsP : Int) - rhsM` in Q24. -/
def checkPolyRowNat (s β₁ pbCap lllNat slackNat u0Max24 : Nat) (lnGb lnClamp : Nat → Nat)
    (isFullSD : Bool) (cuts : List (Nat × Bool × Nat)) : PolyRow → Option (Nat × Nat)
  | .u0Lo => some (20000, 0)
  | .u0Hi => some (u0Max24, 0)
  | .lll j => match Nat.blt j (Nat.sub s 1) with | true => some (lllNat, 0) | false => none
  | .trim => match Nat.ble 1 s with | true => some (0, 0) | false => none
  | .primal a L =>
      let ok := match isFullSD with
        | true => Nat.blt a (Nat.sub s 1) && Nat.ble 2 L && Nat.ble L β₁ && Nat.ble (Nat.add a L) s
        | false =>
            let stop := match Nat.ble pbCap s with | true => pbCap | false => s
            (Nat.beq a 0 && Nat.ble 2 L && Nat.ble L β₁) ||
            (Nat.beq a (Nat.sub β₁ 1) && Nat.ble 2 L && Nat.ble (Nat.add a L) stop)
      match ok with
      | true => some (Nat.mul L (Nat.add (lnGb L) slackNat), 0)
      | false => none
  | .dual ap i =>
      let ok := match isFullSD with
        | true => Nat.blt ap i && Nat.blt i s && Nat.ble (Nat.sub (Nat.add i 1) ap) β₁
        | false =>
            (Nat.ble 1 ap && Nat.blt ap i && Nat.ble i β₁) ||
            (Nat.ble β₁ ap && Nat.blt ap i && Nat.blt i s)
      match ok with
      | true =>
          let L := Nat.sub (Nat.add i 1) ap
          some (Nat.mul L (Nat.add (lnGb L) slackNat), 0)
      | false => none
  | .clamp m =>
      match Nat.ble 2 m && Nat.ble m s with
      | true => some (Nat.mul m (lnClamp m), 0)
      | false => none
  | .cutLe idx =>
      match listGetCut idx cuts with
      | some (_, true, cutNat) =>
          match Nat.ble CUT_SHIFT cutNat with
          | true => some (Nat.sub cutNat CUT_SHIFT, 0)
          | false => some (0, Nat.sub CUT_SHIFT cutNat)
      | _ => none
  | .cutGe idx =>
      match listGetCut idx cuts with
      | some (_, false, cutNat) =>
          match Nat.ble cutNat CUT_SHIFT with
          | true => some (Nat.sub CUT_SHIFT cutNat, 0)
          | false => some (0, Nat.sub cutNat CUT_SHIFT)
      | _ => none

noncomputable def polyRowVal (s : Nat) (cuts : List (Nat × Bool × Nat)) (u : Nat → ℝ) : PolyRow → ℝ
  | .u0Lo => -u 0
  | .u0Hi => u 0
  | .lll j => u j - u (j + 1)
  | .trim => u (s - 1) - u 0
  | .primal a L => ((L - 1 : Nat) : ℝ) * u a - ∑ j ∈ Finset.Ico (a + 1) (a + L), u j
  | .dual ap i => (∑ j ∈ Finset.Ico ap i, u j) - ((i - ap : Nat) : ℝ) * u i
  | .clamp m => -(∑ j ∈ Finset.Ico 0 m, u j)
  | .cutLe idx => match listGetCut idx cuts with | some (i, _, _) => u i | none => 0
  | .cutGe idx => match listGetCut idx cuts with | some (i, _, _) => -u i | none => 0

/-- Pure-`Nat` accumulation of `+v * a_r` into a single MSB `E4Tree` (ZERO `mod`/`div`/`brecOn`!). -/
def addRowE4Pos (s : Nat) (cuts : List (Nat × Bool × Nat)) (row : PolyRow) (v : Nat) (t : E4Tree) : E4Tree :=
  match row with
  | .u0Lo => e4Add4 t 0 0 v 0 0
  | .u0Hi => e4Add4 t 0 v 0 0 0
  | .lll j => e4Add4 (e4Add4 t j v 0 0 0) (Nat.add j 1) 0 v 0 0
  | .trim => e4Add4 (e4Add4 t (Nat.sub s 1) v 0 0 0) 0 0 v 0 0
  | .primal a L => e4Add4 (e4Add4 (e4Add4 t a (Nat.mul (Nat.sub L 1) v) 0 0 0) (Nat.add a 1) 0 0 0 v) (Nat.add a L) 0 0 v 0
  | .dual ap i => e4Add4 (e4Add4 (e4Add4 t i 0 (Nat.mul (Nat.sub i ap) v) 0 0) ap 0 0 v 0) i 0 0 0 v
  | .clamp m => e4Add4 (e4Add4 t 0 0 0 0 v) m 0 0 v 0
  | .cutLe idx => match listGetCut idx cuts with | some (i, _, _) => e4Add4 t i v 0 0 0 | none => t
  | .cutGe idx => match listGetCut idx cuts with | some (i, _, _) => e4Add4 t i 0 v 0 0 | none => t

/-- Pure-`Nat` accumulation of `-v * a_r` into a single MSB `E4Tree`. -/
def addRowE4Neg (s : Nat) (cuts : List (Nat × Bool × Nat)) (row : PolyRow) (v : Nat) (t : E4Tree) : E4Tree :=
  match row with
  | .u0Lo => e4Add4 t 0 v 0 0 0
  | .u0Hi => e4Add4 t 0 0 v 0 0
  | .lll j => e4Add4 (e4Add4 t j 0 v 0 0) (Nat.add j 1) v 0 0 0
  | .trim => e4Add4 (e4Add4 t (Nat.sub s 1) 0 v 0 0) 0 v 0 0 0
  | .primal a L => e4Add4 (e4Add4 (e4Add4 t a 0 (Nat.mul (Nat.sub L 1) v) 0 0) (Nat.add a 1) 0 0 v 0) (Nat.add a L) 0 0 0 v
  | .dual ap i => e4Add4 (e4Add4 (e4Add4 t i (Nat.mul (Nat.sub i ap) v) 0 0 0) ap 0 0 0 v) i 0 0 v 0
  | .clamp m => e4Add4 (e4Add4 t 0 0 0 v 0) m 0 0 0 v
  | .cutLe idx => match listGetCut idx cuts with | some (i, _, _) => e4Add4 t i 0 v 0 0 | none => t
  | .cutGe idx => match listGetCut idx cuts with | some (i, _, _) => e4Add4 t i v 0 0 0 | none => t

def buildRow5Tree (s β₁ pbCap lllNat slackNat u0Max24 : Nat) (lnGb lnClamp : Nat → Nat)
    (isFullSD : Bool) (cuts : List (Nat × Bool × Nat)) :
    Nat → List PolyRow → Row4Tree → Option Row4Tree
  | _, [], t => some t
  | idx, row :: rest, t =>
      match Nat.blt idx 1024 with
      | true =>
          match checkPolyRowNat s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD cuts row with
          | some (rhsP, rhsM) =>
              buildRow5Tree s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD cuts
                (Nat.add idx 1) rest (r5Set5 t idx row rhsP rhsM)
          | none => none
      | false => none

private lemma cutsHold_get_adr {s : Nat} {u : Nat → ℝ} :
    ∀ (cuts : List (Nat × Bool × Nat)) (k : Nat) (c : Nat × Bool × Nat),
      CutsHold s u cuts → listGetCut k cuts = some c →
      1 ≤ c.1 ∧ c.1 < s ∧
        (if c.2.1 then u c.1 ≤ ((c.2.2 : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
         else ((c.2.2 : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u c.1)
  | [], _, _, _, h => by simp [listGetCut] at h
  | _ :: _, 0, _, hcuts, h => by simp only [listGetCut, Option.some.injEq] at h; subst h; exact ⟨hcuts.1, hcuts.2.1, hcuts.2.2.1⟩
  | _ :: rest, k + 1, c, hcuts, h => cutsHold_get_adr rest k c hcuts.2.2.2 h

private def RowValidNat (s : Nat) (cuts : List (Nat × Bool × Nat)) (u : Nat → ℝ)
    (row : PolyRow) (rhsP rhsM : Nat) : Prop :=
  polyRowVal s cuts u row ≤ ((rhsP : ℝ) - (rhsM : ℝ)) / 16777216 ∧
  match row with
  | .u0Lo => 1 ≤ s
  | .u0Hi => 1 ≤ s
  | .lll j => j + 1 < s
  | .trim => 1 ≤ s
  | .primal a L => 2 ≤ L ∧ a + L ≤ s
  | .dual ap i => ap < i ∧ i < s
  | .clamp m => 2 ≤ m ∧ m ≤ s
  | .cutLe idx => ∃ i cutNat, listGetCut idx cuts = some (i, true, cutNat) ∧ i < s
  | .cutGe idx => ∃ i cutNat, listGetCut idx cuts = some (i, false, cutNat) ∧ i < s

private lemma checkPolyRowNat_sound {s β₁ pbCap lllNat slackNat u0Max24 : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD : Bool} {u : Nat → ℝ} {cuts : List (Nat × Bool × Nat)}
    (hprof : PolyProfile s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD u)
    (hcuts : CutsHold s u cuts) {row : PolyRow} {rhsP rhsM : Nat}
    (hchk : checkPolyRowNat s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD cuts row = some (rhsP, rhsM)) :
    RowValidNat s cuts u row rhsP rhsM := by
  have hs1 : 1 ≤ s := by have := hprof.hβ; have := hprof.hs_lo; omega
  cases row with
  | u0Lo =>
    simp only [checkPolyRowNat, Option.some.injEq, Prod.mk.injEq] at hchk; rcases hchk with ⟨rfl, rfl⟩
    exact ⟨by simpa [polyRowVal] using hprof.hu0_lo, hs1⟩
  | u0Hi =>
    simp only [checkPolyRowNat, Option.some.injEq, Prod.mk.injEq] at hchk; rcases hchk with ⟨rfl, rfl⟩
    exact ⟨by simpa [polyRowVal] using hprof.hu0_hi, hs1⟩
  | lll j =>
    dsimp only [checkPolyRowNat] at hchk; rw [nat_sub_eq] at hchk
    by_cases hj : j < s - 1
    · rw [nat_blt_true' hj] at hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hchk; rcases hchk with ⟨rfl, rfl⟩
      exact ⟨by simpa [polyRowVal] using hprof.hlll j hj, by omega⟩
    · rw [nat_blt_false' hj] at hchk; simp at hchk
  | trim =>
    dsimp only [checkPolyRowNat] at hchk; rw [Nat.ble_eq_true_of_le hs1] at hchk
    simp only [Option.some.injEq, Prod.mk.injEq] at hchk; rcases hchk with ⟨rfl, rfl⟩
    exact ⟨by simpa [polyRowVal] using hprof.htrim, hs1⟩
  | primal a L =>
    dsimp only [checkPolyRowNat] at hchk
    cases isFullSD with
    | true =>
      dsimp only [] at hchk
      cases hok : (Nat.blt a (Nat.sub s 1) && Nat.ble 2 L && Nat.ble L β₁ && Nat.ble (Nat.add a L) s)
      · rw [hok] at hchk; simp at hchk
      · rw [hok] at hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hchk; rcases hchk with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq] at hok
        have ha : a < s - 1 := Nat.le_of_ble_eq_true hok.1.1.1
        have hL2 : 2 ≤ L := Nat.le_of_ble_eq_true hok.1.1.2
        have hLβ : L ≤ β₁ := Nat.le_of_ble_eq_true hok.1.2
        have haLs : a + L ≤ s := Nat.le_of_ble_eq_true hok.2
        have h1 := hprof.hprimal a L (by simp [ha, hL2, hLβ, haLs])
        exact ⟨by simpa [polyRowVal, nat_add_eq, nat_mul_eq] using h1, hL2, haLs⟩
    | false =>
      dsimp only [] at hchk
      have hstop : (match Nat.ble pbCap s with | true => pbCap | false => s) = min pbCap s := by
        by_cases h : pbCap ≤ s
        · rw [Nat.ble_eq_true_of_le h, Nat.min_eq_left h]
        · rw [nat_ble_false' h, Nat.min_eq_right (by omega)]
      rw [hstop] at hchk
      cases hok : ((Nat.beq a 0 && Nat.ble 2 L && Nat.ble L β₁) ||
                   (Nat.beq a (Nat.sub β₁ 1) && Nat.ble 2 L && Nat.ble (Nat.add a L) (min pbCap s)))
      · rw [hok] at hchk; simp at hchk
      · rw [hok] at hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hchk; rcases hchk with ⟨rfl, rfl⟩
        have hcond : (a = 0 ∧ 2 ≤ L ∧ L ≤ β₁) ∨ (a = β₁ - 1 ∧ 2 ≤ L ∧ a + L ≤ min pbCap s) := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, nat_add_eq, nat_sub_eq] at hok
          rcases hok with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
          · exact Or.inl ⟨Nat.eq_of_beq_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩
          · exact Or.inr ⟨Nat.eq_of_beq_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩
        have h1 := hprof.hprimal a L (by simpa using hcond)
        have hbounds : 2 ≤ L ∧ a + L ≤ s := by have := hprof.hs_lo; rcases hcond with ⟨rfl, h2, h3⟩ | ⟨_, h2, h3⟩ <;> omega
        exact ⟨by simpa [polyRowVal, nat_add_eq, nat_mul_eq] using h1, hbounds⟩
  | dual ap i =>
    dsimp only [checkPolyRowNat] at hchk
    cases isFullSD with
    | true =>
      dsimp only [] at hchk
      cases hok : (Nat.blt ap i && Nat.blt i s && Nat.ble (Nat.sub (Nat.add i 1) ap) β₁)
      · rw [hok] at hchk; simp at hchk
      · rw [hok] at hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hchk; rcases hchk with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq] at hok
        have hapi : ap < i := Nat.le_of_ble_eq_true hok.1.1
        have his : i < s := Nat.le_of_ble_eq_true hok.1.2
        have hLβ : i + 1 - ap ≤ β₁ := Nat.le_of_ble_eq_true hok.2
        have h1 := hprof.hdual ap i (by simp [hapi, his, hLβ])
        dsimp only [] at h1; rw [show i + 1 - ap - 1 = i - ap by omega] at h1
        exact ⟨by simpa [polyRowVal, nat_add_eq, nat_sub_eq, nat_mul_eq] using h1, hapi, his⟩
    | false =>
      dsimp only [] at hchk
      cases hok : ((Nat.ble 1 ap && Nat.blt ap i && Nat.ble i β₁) ||
                   (Nat.ble β₁ ap && Nat.blt ap i && Nat.blt i s))
      · rw [hok] at hchk; simp at hchk
      · rw [hok] at hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hchk; rcases hchk with ⟨rfl, rfl⟩
        have hcond : (1 ≤ ap ∧ ap < i ∧ i ≤ β₁) ∨ (β₁ ≤ ap ∧ ap < i ∧ i < s) := by
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
          rcases hok with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
          · exact Or.inl ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩
          · exact Or.inr ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩
        have h1 := hprof.hdual ap i (by simpa using hcond)
        dsimp only [] at h1
        have hbounds : ap < i ∧ i < s := by have := hprof.hs_lo; rcases hcond with ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ <;> omega
        rw [show i + 1 - ap - 1 = i - ap by omega] at h1
        exact ⟨by simpa [polyRowVal, nat_add_eq, nat_sub_eq, nat_mul_eq] using h1, hbounds⟩
  | clamp m =>
    dsimp only [checkPolyRowNat] at hchk
    cases hok : (Nat.ble 2 m && Nat.ble m s)
    · rw [hok] at hchk; simp at hchk
    · rw [hok] at hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hchk; rcases hchk with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true] at hok
      have hm2 : 2 ≤ m := Nat.le_of_ble_eq_true hok.1
      have hms : m ≤ s := Nat.le_of_ble_eq_true hok.2
      exact ⟨by simpa [polyRowVal, nat_mul_eq] using hprof.hcl m hm2 hms, hm2, hms⟩
  | cutLe idx =>
    dsimp only [checkPolyRowNat] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUp, cutNat⟩
      cases isUp with
      | false => rw [hget] at hchk; simp at hchk
      | true =>
        rw [hget] at hchk; dsimp only [] at hchk
        have hc := cutsHold_get_adr cuts idx (i, true, cutNat) hcuts hget
        simp only [↓reduceIte] at hc
        by_cases hge : CUT_SHIFT ≤ cutNat
        · rw [Nat.ble_eq_true_of_le hge] at hchk; simp only [Option.some.injEq, Prod.mk.injEq, nat_sub_eq] at hchk; rcases hchk with ⟨rfl, rfl⟩
          refine ⟨?_, i, cutNat, hget, hc.2.1⟩
          dsimp only [polyRowVal]; rw [hget]; rw [Nat.cast_sub hge]; simpa using hc.2.2
        · rw [nat_ble_false' hge] at hchk; simp only [Option.some.injEq, Prod.mk.injEq, nat_sub_eq] at hchk; rcases hchk with ⟨rfl, rfl⟩
          refine ⟨?_, i, cutNat, hget, hc.2.1⟩
          dsimp only [polyRowVal]; rw [hget]; rw [Nat.cast_sub (by omega)]; linarith [hc.2.2]
  | cutGe idx =>
    dsimp only [checkPolyRowNat] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUp, cutNat⟩
      cases isUp with
      | true => rw [hget] at hchk; simp at hchk
      | false =>
        rw [hget] at hchk; dsimp only [] at hchk
        have hc := cutsHold_get_adr cuts idx (i, false, cutNat) hcuts hget
        simp only [Bool.false_eq_true, ↓reduceIte] at hc
        by_cases hle : cutNat ≤ CUT_SHIFT
        · rw [Nat.ble_eq_true_of_le hle] at hchk; simp only [Option.some.injEq, Prod.mk.injEq, nat_sub_eq] at hchk; rcases hchk with ⟨rfl, rfl⟩
          refine ⟨?_, i, cutNat, hget, hc.2.1⟩
          dsimp only [polyRowVal]; rw [hget]; rw [Nat.cast_sub hle]; linarith [hc.2.2]
        · rw [nat_ble_false' hle] at hchk; simp only [Option.some.injEq, Prod.mk.injEq, nat_sub_eq] at hchk; rcases hchk with ⟨rfl, rfl⟩
          refine ⟨?_, i, cutNat, hget, hc.2.1⟩
          dsimp only [polyRowVal]; rw [hget]; rw [Nat.cast_sub (by omega)]; linarith [hc.2.2]

private lemma buildRow5Tree_sound {s β₁ pbCap lllNat slackNat u0Max24 : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD : Bool} {u : Nat → ℝ} {cuts : List (Nat × Bool × Nat)}
    (hprof : PolyProfile s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD u)
    (hcuts : CutsHold s u cuts) :
    ∀ (idx : Nat) (rows : List PolyRow) (t t' : Row4Tree),
      t.AllValid (fun p => RowValidNat s cuts u p.1 p.2.1 p.2.2) →
      buildRow5Tree s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD cuts idx rows t = some t' →
      t'.AllValid (fun p => RowValidNat s cuts u p.1 p.2.1 p.2.2)
  | _, [], t, t', ht, h => by simp only [buildRow5Tree, Option.some.injEq] at h; subst h; exact ht
  | idx, row :: rest, t, t', ht, h => by
      unfold buildRow5Tree at h
      by_cases hi : idx < 1024
      · rw [nat_blt_true' hi] at h
        cases hrow : checkPolyRowNat s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD cuts row with
        | none => rw [hrow] at h; simp at h
        | some r =>
          rcases r with ⟨rhsP, rhsM⟩; rw [hrow] at h
          have hv := checkPolyRowNat_sound hprof hcuts hrow
          exact buildRow5Tree_sound hprof hcuts (idx + 1) rest (r5Set5 t idx row rhsP rhsM) t'
            (r5Set5_valid t idx row rhsP rhsM ht hv) h
      · rw [nat_blt_false' hi] at h; simp at h

private noncomputable def e4LinVal (s : Nat) (t : E4Tree) (u : Nat → ℝ) : ℝ :=
  ∑ j ∈ Finset.range s, ((e4Pt t j + ∑ r ∈ Finset.range (j + 1), e4Df t r : Int) : ℝ) * u j

private lemma e4LinVal_addPt {s : Nat} (hs : s ≤ 255) {t : E4Tree} (ht : t.WF 4)
    (u : Nat → ℝ) {idx : Nat} (hidx : idx < s) (pP pM : Nat) :
    (e4Add4 t idx pP pM 0 0).WF 4 ∧
    e4LinVal s (e4Add4 t idx pP pM 0 0) u = e4LinVal s t u + (((pP : Int) - (pM : Int) : Int) : ℝ) * u idx := by
  obtain ⟨hwf, hval⟩ := e4Add4_spec t idx pP pM 0 0 ht (by omega)
  refine ⟨hwf, ?_⟩
  unfold e4LinVal
  have hdf : ∀ r < s, e4Df (e4Add4 t idx pP pM 0 0) r = e4Df t r := fun r hr => by
    unfold e4Df; rw [hval r (by omega)]; split_ifs <;> simp
  have h1 : ∀ j ∈ Finset.range s,
      ((e4Pt (e4Add4 t idx pP pM 0 0) j + ∑ r ∈ Finset.range (j + 1), e4Df (e4Add4 t idx pP pM 0 0) r : Int) : ℝ) * u j =
      ((e4Pt t j + ∑ r ∈ Finset.range (j + 1), e4Df t r : Int) : ℝ) * u j +
      (if j = idx then (((pP : Int) - (pM : Int) : Int) : ℝ) * u j else 0) := fun j hj => by
    have hjs := Finset.mem_range.mp hj
    have hsum : ∑ r ∈ Finset.range (j + 1), e4Df (e4Add4 t idx pP pM 0 0) r = ∑ r ∈ Finset.range (j + 1), e4Df t r :=
      Finset.sum_congr rfl fun r hr => hdf r (by have := Finset.mem_range.mp hr; omega)
    rw [hsum]; unfold e4Pt; rw [hval j (by omega)]; split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  congr 1; rw [Finset.sum_eq_single idx]
  · simp
  · intro j _ hj; simp [hj]
  · intro hnot; exact absurd (Finset.mem_range.mpr hidx) hnot

private lemma e4LinVal_addDfRange {s : Nat} (hs : s ≤ 255) {t : E4Tree} (ht : t.WF 4)
    (u : Nat → ℝ) {lo hi : Nat} (hlo : lo ≤ hi) (hhi : hi ≤ s) (dP dM : Nat) :
    (e4Add4 (e4Add4 t lo 0 0 dP dM) hi 0 0 dM dP).WF 4 ∧
    e4LinVal s (e4Add4 (e4Add4 t lo 0 0 dP dM) hi 0 0 dM dP) u =
      e4LinVal s t u + (((dP : Int) - (dM : Int) : Int) : ℝ) * ∑ j ∈ Finset.Ico lo hi, u j := by
  obtain ⟨hw1, hv1⟩ := e4Add4_spec t lo 0 0 dP dM ht (by omega)
  obtain ⟨hw2, hv2⟩ := e4Add4_spec (e4Add4 t lo 0 0 dP dM) hi 0 0 dM dP hw1 (by omega)
  refine ⟨hw2, ?_⟩
  unfold e4LinVal
  have hpt_eq : ∀ j < s, e4Pt (e4Add4 (e4Add4 t lo 0 0 dP dM) hi 0 0 dM dP) j = e4Pt t j := fun j hj => by
    unfold e4Pt; rw [hv2 j (by omega)]; split_ifs <;> (rw [hv1 j (by omega)]; split_ifs <;> simp)
  have hsum : ∀ j < s,
      (∑ r ∈ Finset.range (j + 1), e4Df (e4Add4 (e4Add4 t lo 0 0 dP dM) hi 0 0 dM dP) r) =
      (∑ r ∈ Finset.range (j + 1), e4Df t r) + (if lo ≤ j ∧ j < hi then ((dP : Int) - (dM : Int)) else 0) := fun j hj => by
    have hr : ∀ r ∈ Finset.range (j + 1),
        e4Df (e4Add4 (e4Add4 t lo 0 0 dP dM) hi 0 0 dM dP) r =
        e4Df t r + (if r = lo then ((dP : Int) - (dM : Int)) else 0) - (if r = hi then ((dP : Int) - (dM : Int)) else 0) := fun r hr' => by
      have hrlt := Finset.mem_range.mp hr'
      unfold e4Df; rw [hv2 r (by omega)]; split_ifs with h1 <;> (rw [hv1 r (by omega)]; split_ifs <;> omega)
    rw [Finset.sum_congr rfl hr, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ r ∈ Finset.range (j + 1), (if r = lo then ((dP : Int) - (dM : Int)) else 0) = if lo ≤ j then ((dP : Int) - (dM : Int)) else 0 := by
      by_cases h : lo ≤ j
      · rw [if_pos h, Finset.sum_eq_single lo] <;> [simp; (intro r _ hne; simp [hne]); (intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot)]
      · rw [if_neg h]; exact Finset.sum_eq_zero fun r hr' => by have := Finset.mem_range.mp hr'; simp [show r ≠ lo by omega]
    have h2 : ∑ r ∈ Finset.range (j + 1), (if r = hi then ((dP : Int) - (dM : Int)) else 0) = if hi ≤ j then ((dP : Int) - (dM : Int)) else 0 := by
      by_cases h : hi ≤ j
      · rw [if_pos h, Finset.sum_eq_single hi] <;> [simp; (intro r _ hne; simp [hne]); (intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot)]
      · rw [if_neg h]; exact Finset.sum_eq_zero fun r hr' => by have := Finset.mem_range.mp hr'; simp [show r ≠ hi by omega]
    rw [h1, h2]
    by_cases hlj : lo ≤ j <;> by_cases hjh : j < hi
    · simp [hlj, hjh, show ¬(hi ≤ j) by omega]
    · simp [hlj, hjh, show hi ≤ j by omega]
    · simp [hlj, hjh, show ¬(hi ≤ j) by omega]
    · omega
  have h1 : ∀ j ∈ Finset.range s,
      ((e4Pt (e4Add4 (e4Add4 t lo 0 0 dP dM) hi 0 0 dM dP) j +
        ∑ r ∈ Finset.range (j + 1), e4Df (e4Add4 (e4Add4 t lo 0 0 dP dM) hi 0 0 dM dP) r : Int) : ℝ) * u j =
      ((e4Pt t j + ∑ r ∈ Finset.range (j + 1), e4Df t r : Int) : ℝ) * u j +
      (if lo ≤ j ∧ j < hi then (((dP : Int) - (dM : Int) : Int) : ℝ) * u j else 0) := fun j hj => by
    have hjs := Finset.mem_range.mp hj
    rw [hpt_eq j hjs, hsum j hjs]; split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  congr 1; rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := Finset.Ico lo hi) (by intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)]
  · exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2]
  · intro j _ hnot; simp only [Finset.mem_Ico] at hnot; simp [hnot]

private lemma addRowE4Pos_sound {s : Nat} (hs : s ≤ 255) {cuts : List (Nat × Bool × Nat)}
    {u : Nat → ℝ} {row : PolyRow} {rhsP rhsM : Nat} (hv : RowValidNat s cuts u row rhsP rhsM)
    (v : Nat) {t : E4Tree} (ht : t.WF 4) :
    (addRowE4Pos s cuts row v t).WF 4 ∧
    e4LinVal s (addRowE4Pos s cuts row v t) u = e4LinVal s t u + (v : ℝ) * polyRowVal s cuts u row := by
  unfold RowValidNat at hv
  cases row with
  | u0Lo =>
    have hs1 : 1 ≤ s := hv.2
    obtain ⟨hw, h1⟩ := e4LinVal_addPt hs ht u (idx := 0) (by omega) 0 v
    exact ⟨hw, by simp only [addRowE4Pos, polyRowVal]; rw [h1]; push_cast; ring⟩
  | u0Hi =>
    have hs1 : 1 ≤ s := hv.2
    obtain ⟨hw, h1⟩ := e4LinVal_addPt hs ht u (idx := 0) (by omega) v 0
    exact ⟨hw, by simp only [addRowE4Pos, polyRowVal]; rw [h1]; push_cast; ring⟩
  | lll j =>
    have hj : j + 1 < s := hv.2
    obtain ⟨hw1, h1⟩ := e4LinVal_addPt hs ht u (idx := j) (by omega) v 0
    obtain ⟨hw2, h2⟩ := e4LinVal_addPt hs hw1 u (idx := j + 1) hj 0 v
    exact ⟨hw2, by simp only [addRowE4Pos, polyRowVal, nat_add_eq]; rw [h2, h1]; push_cast; ring⟩
  | trim =>
    have hs1 : 1 ≤ s := hv.2
    obtain ⟨hw1, h1⟩ := e4LinVal_addPt hs ht u (idx := s - 1) (by omega) v 0
    obtain ⟨hw2, h2⟩ := e4LinVal_addPt hs hw1 u (idx := 0) (by omega) 0 v
    exact ⟨hw2, by simp only [addRowE4Pos, polyRowVal, nat_sub_eq]; rw [h2, h1]; push_cast; ring⟩
  | primal a L =>
    obtain ⟨hL2, haLs⟩ := hv.2
    obtain ⟨hw1, h1⟩ := e4LinVal_addPt hs ht u (idx := a) (by omega) ((L - 1) * v) 0
    obtain ⟨hw2, h2⟩ := e4LinVal_addDfRange hs hw1 u (lo := a + 1) (hi := a + L) (by omega) haLs 0 v
    exact ⟨hw2, by simp only [addRowE4Pos, polyRowVal, nat_add_eq, nat_sub_eq, nat_mul_eq]; rw [h2, h1]; push_cast; ring⟩
  | dual ap i =>
    obtain ⟨hapi, his⟩ := hv.2
    obtain ⟨hw1, h1⟩ := e4LinVal_addPt hs ht u (idx := i) his 0 ((i - ap) * v)
    obtain ⟨hw2, h2⟩ := e4LinVal_addDfRange hs hw1 u hapi.le his.le v 0
    exact ⟨hw2, by simp only [addRowE4Pos, polyRowVal, nat_sub_eq, nat_mul_eq]; rw [h2, h1]; push_cast; ring⟩
  | clamp m =>
    obtain ⟨hm2, hms⟩ := hv.2
    obtain ⟨hw2, h2⟩ := e4LinVal_addDfRange hs ht u (Nat.zero_le m) hms 0 v
    exact ⟨hw2, by simp only [addRowE4Pos, polyRowVal]; rw [h2]; push_cast; ring⟩
  | cutLe idx =>
    obtain ⟨i, cutNat, hget, his⟩ := hv.2
    obtain ⟨hw1, h1⟩ := e4LinVal_addPt hs ht u (idx := i) his v 0
    exact ⟨by simpa [addRowE4Pos, hget] using hw1, by simp only [addRowE4Pos, polyRowVal, hget]; rw [h1]; push_cast; ring⟩
  | cutGe idx =>
    obtain ⟨i, cutNat, hget, his⟩ := hv.2
    obtain ⟨hw1, h1⟩ := e4LinVal_addPt hs ht u (idx := i) his 0 v
    exact ⟨by simpa [addRowE4Pos, hget] using hw1, by simp only [addRowE4Pos, polyRowVal, hget]; rw [h1]; push_cast; ring⟩

private lemma addRowE4Neg_sound {s : Nat} (hs : s ≤ 255) {cuts : List (Nat × Bool × Nat)}
    {u : Nat → ℝ} {row : PolyRow} {rhsP rhsM : Nat} (hv : RowValidNat s cuts u row rhsP rhsM)
    (v : Nat) {t : E4Tree} (ht : t.WF 4) :
    (addRowE4Neg s cuts row v t).WF 4 ∧
    e4LinVal s (addRowE4Neg s cuts row v t) u = e4LinVal s t u - (v : ℝ) * polyRowVal s cuts u row := by
  unfold RowValidNat at hv
  cases row with
  | u0Lo =>
    have hs1 : 1 ≤ s := hv.2
    obtain ⟨hw, h1⟩ := e4LinVal_addPt hs ht u (idx := 0) (by omega) v 0
    exact ⟨hw, by simp only [addRowE4Neg, polyRowVal]; rw [h1]; push_cast; ring⟩
  | u0Hi =>
    have hs1 : 1 ≤ s := hv.2
    obtain ⟨hw, h1⟩ := e4LinVal_addPt hs ht u (idx := 0) (by omega) 0 v
    exact ⟨hw, by simp only [addRowE4Neg, polyRowVal]; rw [h1]; push_cast; ring⟩
  | lll j =>
    have hj : j + 1 < s := hv.2
    obtain ⟨hw1, h1⟩ := e4LinVal_addPt hs ht u (idx := j) (by omega) 0 v
    obtain ⟨hw2, h2⟩ := e4LinVal_addPt hs hw1 u (idx := j + 1) hj v 0
    exact ⟨hw2, by simp only [addRowE4Neg, polyRowVal, nat_add_eq]; rw [h2, h1]; push_cast; ring⟩
  | trim =>
    have hs1 : 1 ≤ s := hv.2
    obtain ⟨hw1, h1⟩ := e4LinVal_addPt hs ht u (idx := s - 1) (by omega) 0 v
    obtain ⟨hw2, h2⟩ := e4LinVal_addPt hs hw1 u (idx := 0) (by omega) v 0
    exact ⟨hw2, by simp only [addRowE4Neg, polyRowVal, nat_sub_eq]; rw [h2, h1]; push_cast; ring⟩
  | primal a L =>
    obtain ⟨hL2, haLs⟩ := hv.2
    obtain ⟨hw1, h1⟩ := e4LinVal_addPt hs ht u (idx := a) (by omega) 0 ((L - 1) * v)
    obtain ⟨hw2, h2⟩ := e4LinVal_addDfRange hs hw1 u (lo := a + 1) (hi := a + L) (by omega) haLs v 0
    exact ⟨hw2, by simp only [addRowE4Neg, polyRowVal, nat_add_eq, nat_sub_eq, nat_mul_eq]; rw [h2, h1]; push_cast; ring⟩
  | dual ap i =>
    obtain ⟨hapi, his⟩ := hv.2
    obtain ⟨hw1, h1⟩ := e4LinVal_addPt hs ht u (idx := i) his ((i - ap) * v) 0
    obtain ⟨hw2, h2⟩ := e4LinVal_addDfRange hs hw1 u hapi.le his.le 0 v
    exact ⟨hw2, by simp only [addRowE4Neg, polyRowVal, nat_sub_eq, nat_mul_eq]; rw [h2, h1]; push_cast; ring⟩
  | clamp m =>
    obtain ⟨hm2, hms⟩ := hv.2
    obtain ⟨hw2, h2⟩ := e4LinVal_addDfRange hs ht u (Nat.zero_le m) hms v 0
    exact ⟨hw2, by simp only [addRowE4Neg, polyRowVal]; rw [h2]; push_cast; ring⟩
  | cutLe idx =>
    obtain ⟨i, cutNat, hget, his⟩ := hv.2
    obtain ⟨hw1, h1⟩ := e4LinVal_addPt hs ht u (idx := i) his 0 v
    exact ⟨by simpa [addRowE4Neg, hget] using hw1, by simp only [addRowE4Neg, polyRowVal, hget]; rw [h1]; push_cast; ring⟩
  | cutGe idx =>
    obtain ⟨i, cutNat, hget, his⟩ := hv.2
    obtain ⟨hw1, h1⟩ := e4LinVal_addPt hs ht u (idx := i) his v 0
    exact ⟨by simpa [addRowE4Neg, hget] using hw1, by simp only [addRowE4Neg, polyRowVal, hget]; rw [h1]; push_cast; ring⟩

/-! ## Section 3: `O(nnz)` Unrolled 4-Level Jump Sweeps & `Δ²` `mgnLll` Accumulation -/

private lemma abel_tele_aux (d : Nat → Int) (u : Nat → ℝ) :
    ∀ m, 1 ≤ m →
      ∑ k ∈ Finset.range m, (d k : ℝ) * u k =
        ((∑ t ∈ Finset.range m, d t : Int) : ℝ) * u (m - 1) +
        ∑ k ∈ Finset.range (m - 1), ((∑ t ∈ Finset.range (k + 1), d t : Int) : ℝ) * (u k - u (k + 1))
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
      have ih := abel_tele_aux d u (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih
      rw [show m + 2 - 1 = m + 1 by omega]
      rw [Finset.sum_range_succ (fun k => (d k : ℝ) * u k), ih,
          Finset.sum_range_succ (fun k => ((∑ t ∈ Finset.range (k + 1), d t : Int) : ℝ) * (u k - u (k + 1))),
          Finset.sum_range_succ d (m + 1)]
      push_cast; ring

private lemma abel_tele_neg {s : Nat} (hs : 1 ≤ s) (c : Nat → Int) (u : Nat → ℝ)
    (hq : ∑ t ∈ Finset.range s, (-c t) = 0) :
    -(∑ k ∈ Finset.range s, (c k : ℝ) * u k) =
      ∑ k ∈ Finset.range (s - 1), ((∑ t ∈ Finset.range (k + 1), (-c t) : Int) : ℝ) * (u k - u (k + 1)) := by
  have h := abel_tele_aux (fun k => -c k) u s hs
  rw [hq] at h; simp only [Int.cast_zero, zero_mul, zero_add] at h
  have hneg : ∑ k ∈ Finset.range s, ((-c k : Int) : ℝ) * u k = -(∑ k ∈ Finset.range s, (c k : ℝ) * u k) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  linarith

private lemma norm_pair_eq (a b : Nat) :
    let r := match Nat.ble b a with | true => (Nat.sub a b, 0) | false => (0, Nat.sub b a)
    (r.1 : Int) - (r.2 : Int) = (a : Int) - (b : Int) ∧ (r.1 = 0 ∨ r.2 = 0) := by
  dsimp only []
  by_cases h : b ≤ a
  · rw [Nat.ble_eq_true_of_le h]; exact ⟨by simp only [nat_sub_eq, Nat.cast_zero, sub_zero]; omega, Or.inr rfl⟩
  · rw [nat_ble_false' h]; exact ⟨by simp only [nat_sub_eq, Nat.cast_zero, zero_sub]; omega, Or.inl rfl⟩

private lemma sum_arith_prog_two (a d : Int) :
    ∀ L : Nat, 2 * (∑ i ∈ Finset.range L, (a + (i : Int) * d)) =
      (L : Int) * (2 * a + ((L : Int) - 1) * d)
  | 0 => by simp
  | L + 1 => by
      rw [Finset.sum_range_succ, mul_add, sum_arith_prog_two a d L]
      push_cast; ring

private lemma sum_arith_nat_div2 {a b : Nat} {d : Int} {L : Nat}
    (hL : 1 ≤ L) (hb : (b : Int) = (a : Int) + ((L - 1 : Nat) : Int) * d) :
    ((Nat.div (Nat.mul L (Nat.add a b)) 2 : Nat) : Int) =
      ∑ i ∈ Finset.range L, ((a : Int) + (i : Int) * d) := by
  have h2 := sum_arith_prog_two (a : Int) d L
  have hLm1 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
  rw [hLm1] at hb
  have hEq : (L : Int) * ((a : Int) + (b : Int)) = 2 * (∑ i ∈ Finset.range L, ((a : Int) + (i : Int) * d)) := by
    rw [h2, hb]; ring
  have hNat2 : L * (a + b) = 2 * ((L * (a + b)) / 2) := by
    have hdiv : 2 ∣ L * (a + b) := by
      have : (2 : Int) ∣ ((L * (a + b) : Nat) : Int) := ⟨∑ i ∈ Finset.range L, ((a : Int) + (i : Int) * d), by push_cast; exact hEq⟩
      exact Int.ofNat_dvd.mp this
    exact (Nat.mul_div_cancel' hdiv).symm
  rw [nat_div_eq, nat_mul_eq, nat_add_eq]
  have hI : (2 : Int) * (((L * (a + b)) / 2 : Nat) : Int) = ((L * (a + b) : Nat) : Int) := by exact_mod_cast hNat2.symm
  have hcast : ((L * (a + b) : Nat) : Int) = (L : Int) * ((a : Int) + (b : Int)) := by push_cast; rfl
  linarith

private def e4Coeff (t : E4Tree) (k : Nat) : Int := e4Pt t k + ∑ r ∈ Finset.range (k + 1), e4Df t r
private def e4Q (t : E4Tree) (k : Nat) : Int := ∑ j ∈ Finset.range (k + 1), (-e4Coeff t j)
private noncomputable def lllSlackR (lllNat : Nat) (u : Nat → ℝ) (k : Nat) : ℝ :=
  (lllNat : ℝ) / 16777216 - (u k - u (k + 1))

private lemma e4Q_zero_gap {t : E4Tree} {cur L : Nat} {run d : Int}
    (hrun : run = ∑ r ∈ Finset.range cur, e4Df t r)
    (hzero : ∀ k, cur ≤ k → k < cur + L → e4Pt t k = 0 ∧ e4Df t k = 0)
    (hd : d = -run) :
    ∀ i ≤ L,
      (∑ r ∈ Finset.range (cur + i), e4Df t r) = run ∧
      (∑ j ∈ Finset.range (cur + i), (-e4Coeff t j)) =
        (∑ j ∈ Finset.range cur, (-e4Coeff t j)) + (i : Int) * d := by
  intro i hi
  induction i with
  | zero => simp [hrun]
  | succ i ih =>
    obtain ⟨hr, hq⟩ := ih (by omega)
    have hz := hzero (cur + i) (by omega) (by omega)
    have hr' : ∑ r ∈ Finset.range (cur + (i + 1)), e4Df t r = run := by
      rw [show cur + (i + 1) = (cur + i) + 1 by omega, Finset.sum_range_succ, hr, hz.2, add_zero]
    have hc : e4Coeff t (cur + i) = run := by
      unfold e4Coeff; rw [hz.1, zero_add]; exact hr'
    refine ⟨hr', ?_⟩
    rw [show cur + (i + 1) = (cur + i) + 1 by omega, Finset.sum_range_succ, hq, hc, hd]
    push_cast; ring

-- =====================================================================
-- 3A. O(nnz) Nonneg Jump Sweep (`sweepE4` for `shift` & `rootBox`)
-- =====================================================================

def jumpEnd (last lllNat cur runP runM qP sumQ : Nat) : Option Nat :=
  let L := Nat.sub last cur
  let qLastM1_P := Nat.add qP (Nat.mul L runM)
  let qLastM1_M := Nat.mul L runP
  match Nat.ble qLastM1_M qLastM1_P with
  | false => none
  | true =>
      let qEnd := Nat.sub qLastM1_P qLastM1_M
      match Nat.beq (Nat.add qEnd runM) runP with
      | false => none
      | true =>
          let gapSum := match Nat.beq L 0 with
            | true => 0
            | false => Nat.div (Nat.mul L (Nat.add (Nat.sub (Nat.add qP runM) runP) qEnd)) 2
          some (Nat.mul (Nat.add sumQ gapSum) lllNat)

def stepEvt (last k pP pM dP dM : Nat) (st : Option (Nat × Nat × Nat × Nat × Nat)) :
    Option (Nat × Nat × Nat × Nat × Nat) :=
  match st with
  | none => none
  | some (cur, runP, runM, qP, sumQ) =>
      match Nat.blt last k with
      | true => some (cur, runP, runM, qP, sumQ)
      | false =>
          let L := Nat.sub k cur
          let qBeforeP := Nat.add qP (Nat.mul L runM)
          let qBeforeM := Nat.mul L runP
          match Nat.ble qBeforeM qBeforeP with
          | false => none
          | true =>
              let qBefore := Nat.sub qBeforeP qBeforeM
              let gapSum := match Nat.beq L 0 with
                | true => 0
                | false => Nat.div (Nat.mul L (Nat.add (Nat.sub (Nat.add qP runM) runP) qBefore)) 2
              let rP1 := Nat.add runP dP
              let rM1 := Nat.add runM dM
              let (runP', runM') := match Nat.ble rM1 rP1 with
                | true => (Nat.sub rP1 rM1, 0) | false => (0, Nat.sub rM1 rP1)
              let qAtP := Nat.add (Nat.add qBefore pM) runM'
              let qAtM := Nat.add pP runP'
              match Nat.beq k last with
              | true =>
                  match Nat.beq qAtP qAtM with
                  | true => some (Nat.add last 1, 0, 0, 0, Nat.add sumQ gapSum)
                  | false => none
              | false =>
                  match Nat.ble qAtM qAtP with
                  | false => none
                  | true =>
                      let qAt := Nat.sub qAtP qAtM
                      some (Nat.add k 1, runP', runM', qAt, Nat.add (Nat.add sumQ gapSum) qAt)

def walk0 (last base : Nat) (t : E4Tree) (st : Option (Nat × Nat × Nat × Nat × Nat)) :=
  match t with | .leaf pP pM dP dM => stepEvt last base pP pM dP dM st | _ => st
def walk1 (last base : Nat) (t : E4Tree) (st : Option (Nat × Nat × Nat × Nat × Nat)) :=
  match t with | .node c0 c1 c2 c3 => (match Nat.blt last base with | true => st | false => walk0 last (Nat.add base 3) c3 (walk0 last (Nat.add base 2) c2 (walk0 last (Nat.add base 1) c1 (walk0 last base c0 st)))) | _ => st
def walk2 (last base : Nat) (t : E4Tree) (st : Option (Nat × Nat × Nat × Nat × Nat)) :=
  match t with | .node c0 c1 c2 c3 => (match Nat.blt last base with | true => st | false => walk1 last (Nat.add base 12) c3 (walk1 last (Nat.add base 8) c2 (walk1 last (Nat.add base 4) c1 (walk1 last base c0 st)))) | _ => st
def walk3 (last base : Nat) (t : E4Tree) (st : Option (Nat × Nat × Nat × Nat × Nat)) :=
  match t with | .node c0 c1 c2 c3 => (match Nat.blt last base with | true => st | false => walk2 last (Nat.add base 48) c3 (walk2 last (Nat.add base 32) c2 (walk2 last (Nat.add base 16) c1 (walk2 last base c0 st)))) | _ => st
def walk4 (last : Nat) (t : E4Tree) (st : Option (Nat × Nat × Nat × Nat × Nat)) :=
  match t with | .node c0 c1 c2 c3 => walk3 last 192 c3 (walk3 last 128 c2 (walk3 last 64 c1 (walk3 last 0 c0 st))) | _ => st

def sweepE4 (s lllNat : Nat) (t : E4Tree) : Option Nat :=
  let last := Nat.sub s 1
  match walk4 last t (some (0, 0, 0, 0, 0)) with
  | none => none
  | some (cur, runP, runM, qP, sumQ) =>
      match Nat.ble cur last with
      | false => some (Nat.mul sumQ lllNat)
      | true => jumpEnd last lllNat cur runP runM qP sumQ

private def SweepNonnegInv (s lllNat : Nat) (t : E4Tree) (u : Nat → ℝ) (bound : Nat) :
    Option (Nat × Nat × Nat × Nat × Nat) → Prop
  | none => True
  | some (cur, runP, runM, qP, sumQ) =>
      cur ≤ min bound s ∧
      (runP = 0 ∨ runM = 0) ∧
      (cur < s → (runP : Int) - (runM : Int) = ∑ r ∈ Finset.range cur, e4Df t r) ∧
      (cur < s → (qP : Int) = ∑ j ∈ Finset.range cur, (-e4Coeff t j)) ∧
      (cur = s → ∑ j ∈ Finset.range s, (-e4Coeff t j) = 0) ∧
      (∀ k, cur ≤ k → k < min bound s → e4Pt t k = 0 ∧ e4Df t k = 0) ∧
      ∑ k ∈ Finset.range (min cur (s - 1)), (e4Q t k : ℝ) * (u k - u (k + 1)) ≤
        ((sumQ : ℝ) * (lllNat : ℝ)) / 16777216

private lemma nonneg_gap_bound {s lllNat cur L runP runM qP qEnd : Nat} {t : E4Tree} {u : Nat → ℝ}
    (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216)
    (hbound : cur + L ≤ s - 1)
    (hrun : (runP : Int) - (runM : Int) = ∑ r ∈ Finset.range cur, e4Df t r)
    (hq : (qP : Int) = ∑ j ∈ Finset.range cur, (-e4Coeff t j))
    (hzero : ∀ k, cur ≤ k → k < cur + L → e4Pt t k = 0 ∧ e4Df t k = 0)
    (hle : L * runP ≤ qP + L * runM) (hqEnd : qEnd = qP + L * runM - L * runP) :
    let gapSum := match Nat.beq L 0 with
      | true => 0
      | false => Nat.div (Nat.mul L (Nat.add (Nat.sub (Nat.add qP runM) runP) qEnd)) 2
    (∑ r ∈ Finset.range (cur + L), e4Df t r) = (runP : Int) - (runM : Int) ∧
    (∑ j ∈ Finset.range (cur + L), (-e4Coeff t j)) = (qEnd : Int) ∧
    ∑ k ∈ Finset.Ico cur (cur + L), (e4Q t k : ℝ) * (u k - u (k + 1)) ≤
      ((gapSum : ℝ) * (lllNat : ℝ)) / 16777216 := by
  dsimp only []
  set d : Int := (runM : Int) - (runP : Int)
  have hg := e4Q_zero_gap (t := t) (cur := cur) (L := L) (run := (runP : Int) - (runM : Int)) (d := d) hrun hzero (by dsimp [d]; ring)
  have hqEndI : (qEnd : Int) = (qP : Int) + (L : Int) * d := by
    rw [hqEnd, Nat.cast_sub hle]; dsimp [d]; push_cast; ring
  refine ⟨(hg L le_rfl).1, by rw [(hg L le_rfl).2, ← hq, hqEndI], ?_⟩
  by_cases hL0 : L = 0
  · subst hL0; simp
  · rw [nat_beq_false' hL0]
    have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
    have hfirst_nn : runP ≤ qP + runM := by
      have hleI : (L : Int) * (runP : Int) ≤ (qP : Int) + (L : Int) * (runM : Int) := by exact_mod_cast hle
      have : (0 : Int) ≤ (qP : Int) + (L : Int) * ((runM : Int) - (runP : Int)) := by linarith
      have : (0 : Int) ≤ (qP : Int) + ((runM : Int) - (runP : Int)) := by nlinarith
      omega
    set aNat := qP + runM - runP
    have haI : (aNat : Int) = (qP : Int) + d := by
      dsimp [aNat, d]; rw [Nat.cast_sub hfirst_nn]; push_cast; ring
    have hbI : (qEnd : Int) = (aNat : Int) + ((L - 1 : Nat) : Int) * d := by
      rw [hqEndI, haI]; have : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
      rw [this]; ring
    have hsum_eq := sum_arith_nat_div2 (a := aNat) (b := qEnd) (d := d) (L := L) hL1 hbI
    have hpt : ∀ k ∈ Finset.Ico cur (cur + L), (e4Q t k : ℝ) * (u k - u (k + 1)) ≤ (e4Q t k : ℝ) * ((lllNat : ℝ) / 16777216) := fun k hk => by
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hk2 := (Finset.mem_Ico.mp hk).2
      have hq_k : e4Q t k = (aNat : Int) + ((k - cur : Nat) : Int) * d := by
        unfold e4Q; rw [show k + 1 = cur + (k - cur + 1) by omega, (hg (k - cur + 1) (by omega)).2, ← hq, haI]
        push_cast; ring
      have hq_nn : (0 : Int) ≤ e4Q t k := by
        rw [hq_k]
        by_cases hd0 : 0 ≤ d
        · nlinarith
        · have : ((k - cur : Nat) : Int) ≤ ((L - 1 : Nat) : Int) := by omega
          nlinarith
      exact mul_le_mul_of_nonneg_left (hlll k (by omega)) (by exact_mod_cast hq_nn)
    have hIco_sum : ∑ k ∈ Finset.Ico cur (cur + L), e4Q t k = ∑ i ∈ Finset.range L, ((aNat : Int) + (i : Int) * d) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiL := Finset.mem_range.mp hi
      unfold e4Q; rw [show cur + i + 1 = cur + (i + 1) by omega, (hg (i + 1) (by omega)).2, ← hq, haI]
      push_cast; ring
    calc ∑ k ∈ Finset.Ico cur (cur + L), (e4Q t k : ℝ) * (u k - u (k + 1))
        ≤ ∑ k ∈ Finset.Ico cur (cur + L), (e4Q t k : ℝ) * ((lllNat : ℝ) / 16777216) := Finset.sum_le_sum hpt
      _ = ((∑ k ∈ Finset.Ico cur (cur + L), e4Q t k : Int) : ℝ) * ((lllNat : ℝ) / 16777216) := by rw [← Finset.sum_mul]; push_cast; rfl
      _ = (((Nat.div (Nat.mul L (Nat.add (Nat.sub (Nat.add qP runM) runP) qEnd)) 2 : Nat) : ℝ) * (lllNat : ℝ)) / 16777216 := by
          rw [hIco_sum, ← hsum_eq, Int.cast_natCast]; dsimp only [aNat]
          simp only [nat_div_eq, nat_mul_eq, nat_add_eq, nat_sub_eq]; ring

private lemma stepEvt_sound {s lllNat k pP pM dP dM : Nat} {t : E4Tree} {u : Nat → ℝ}
    (hs1 : 1 ≤ s) (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216)
    (heq : e4Sem 4 t k = ((pP : Int) - (pM : Int), (dP : Int) - (dM : Int)))
    {st : Option (Nat × Nat × Nat × Nat × Nat)} (hinv : SweepNonnegInv s lllNat t u k st) :
    SweepNonnegInv s lllNat t u (k + 1) (stepEvt (s - 1) k pP pM dP dM st) := by
  cases st with
  | none => trivial
  | some st0 =>
    rcases st0 with ⟨cur, runP, runM, qP, sumQ⟩
    rcases hinv with ⟨hcur, hnorm, hrun, hq, hdone, hzero, hsum⟩
    unfold stepEvt; dsimp only []
    by_cases hlt : s - 1 < k
    · rw [nat_blt_true' hlt]; dsimp only [SweepNonnegInv]
      have hm1 : min (k + 1) s = min k s := by omega
      rw [hm1]; exact ⟨hcur, hnorm, hrun, hq, hdone, hzero, hsum⟩
    · rw [nat_blt_false' hlt]; dsimp only []
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
      have hks : k < s := by omega
      have hcur_le : cur ≤ k := by omega
      set L := k - cur
      cases hble : Nat.ble (L * runP) (qP + L * runM)
      · trivial
      · dsimp only []
        have hle : L * runP ≤ qP + L * runM := Nat.le_of_ble_eq_true hble
        set qBefore := qP + L * runM - L * runP
        set gapSum := match Nat.beq L 0 with | true => 0 | false => L * (qP + runM - runP + qBefore) / 2
        obtain ⟨hrun_k, hq_k, hgap_le⟩ := nonneg_gap_bound hlll (cur := cur) (L := L) (by omega)
          (hrun (by omega)) (hq (by omega)) (fun x hx1 hx2 => hzero x hx1 (by omega)) hle rfl
        have hcurL : cur + L = k := by omega
        rw [hcurL] at hrun_k hq_k hgap_le
        simp only [nat_div_eq, nat_mul_eq, nat_add_eq, nat_sub_eq] at hgap_le
        have hrN := norm_pair_eq (runP + dP) (runM + dM)
        simp only [nat_add_eq, nat_sub_eq] at hrN
        set rN := match Nat.ble (runM + dM) (runP + dP) with
          | true => (runP + dP - (runM + dM), 0) | false => (0, runM + dM - (runP + dP))
        have hrun_next : (rN.1 : Int) - (rN.2 : Int) = ∑ r ∈ Finset.range (k + 1), e4Df t r := by
          rw [Finset.sum_range_succ, hrun_k]
          have h1 : (rN.1 : Int) - (rN.2 : Int) = ((runP + dP : Nat) : Int) - ((runM + dM : Nat) : Int) := hrN.1
          have hd_eq : e4Df t k = (dP : Int) - (dM : Int) := by unfold e4Df; rw [heq]
          rw [h1, hd_eq]; push_cast; ring
        have hpt_eq : e4Pt t k = (pP : Int) - (pM : Int) := by unfold e4Pt; rw [heq]
        have hq_next : ((qBefore + pM + rN.2 : Nat) : Int) - ((pP + rN.1 : Nat) : Int) = ∑ j ∈ Finset.range (k + 1), (-e4Coeff t j) := by
          rw [Finset.sum_range_succ, hq_k]; unfold e4Coeff; rw [hpt_eq, ← hrun_next]; push_cast; ring
        have hsum_k : ∑ j ∈ Finset.range k, (e4Q t j : ℝ) * (u j - u (j + 1)) ≤ ((sumQ + gapSum : Nat) : ℝ) * (lllNat : ℝ) / 16777216 := by
          have hsp : Finset.range k = Finset.range cur ∪ Finset.Ico cur k := by ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range cur) (Finset.Ico cur k) := Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hsp, Finset.sum_union hdisj]
          have hminC : min cur (s - 1) = cur := by omega
          rw [hminC] at hsum; dsimp only [gapSum]
          cases hL0 : L.beq 0 <;> simp only [hL0] at hgap_le ⊢ <;> push_cast <;> linarith only [hsum, hgap_le]
        by_cases hklast : k = s - 1
        · rw [show Nat.beq k (s - 1) = true from by rw [hklast]; exact Nat.beq_refl _]; dsimp only []
          cases hbq : Nat.beq (qBefore + pM + rN.2) (pP + rN.1)
          · trivial
          · dsimp only [SweepNonnegInv]
            have heq0 : qBefore + pM + rN.2 = pP + rN.1 := Nat.eq_of_beq_eq_true hbq
            have hk1s : k + 1 = s := by omega
            refine ⟨by omega, Or.inl rfl, fun h => by omega, fun h => by omega, fun _ => ?_, fun x hx1 hx2 => by omega, ?_⟩
            · rw [← hk1s, ← hq_next, heq0]; simp
            · rw [show min (s - 1 + 1) (s - 1) = k by omega]; exact hsum_k
        · rw [nat_beq_false' hklast]; dsimp only []
          cases hqm : Nat.ble (pP + rN.1) (qBefore + pM + rN.2)
          · trivial
          · dsimp only [SweepNonnegInv]
            have hle_at : pP + rN.1 ≤ qBefore + pM + rN.2 := Nat.le_of_ble_eq_true hqm
            set qAt := qBefore + pM + rN.2 - (pP + rN.1)
            have hqAt_eq : (qAt : Int) = ∑ j ∈ Finset.range (k + 1), (-e4Coeff t j) := by
              rw [← hq_next]; dsimp [qAt]; omega
            refine ⟨by omega, hrN.2, fun _ => hrun_next, fun _ => hqAt_eq, fun h => by omega, fun x hx1 hx2 => by omega, ?_⟩
            rw [show min (k + 1) (s - 1) = k + 1 by omega, Finset.sum_range_succ]
            have hstep : (e4Q t k : ℝ) * (u k - u (k + 1)) ≤ ((qAt : ℝ) * (lllNat : ℝ)) / 16777216 := by
              have : e4Q t k = (qAt : Int) := hqAt_eq.symm
              rw [this]; push_cast
              have := mul_le_mul_of_nonneg_left (hlll k (by omega)) (Nat.cast_nonneg qAt)
              linarith
            push_cast at hsum_k ⊢; linarith only [hsum_k, hstep]

private lemma walk_step_sound {s lllNat d : Nat} {tRoot : E4Tree} {u : Nat → ℝ}
    {w : Nat → Nat → E4Tree → Option (Nat × Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat × Nat)}
    (hw : ∀ base sub st, sub.WF d → base + 4 ^ d ≤ 256 →
      (∀ j < 4 ^ d, e4Sem d sub j = e4Sem 4 tRoot (base + j)) →
      SweepNonnegInv s lllNat tRoot u base st → SweepNonnegInv s lllNat tRoot u (base + 4 ^ d) (w (s - 1) base sub st))
    (base : Nat) (sub : E4Tree) (st : Option (Nat × Nat × Nat × Nat × Nat)) :
    sub.WF (d + 1) → base + 4 * 4 ^ d ≤ 256 →
    (∀ j < 4 * 4 ^ d, e4Sem (d + 1) sub j = e4Sem 4 tRoot (base + j)) →
    SweepNonnegInv s lllNat tRoot u base st →
    let B := 4 ^ d
    SweepNonnegInv s lllNat tRoot u (base + 4 * B)
      (match sub with
       | .node c0 c1 c2 c3 =>
           match Nat.blt (s - 1) base with
           | true => st
           | false => w (s - 1) (Nat.add base (3 * B)) c3
               (w (s - 1) (Nat.add base (2 * B)) c2
                 (w (s - 1) (Nat.add base B) c1 (w (s - 1) base c0 st)))
       | _ => st) := by
  intro hsub hbase heq hinv
  dsimp only []; set B := 4 ^ d
  cases sub with
  | leaf _ _ _ _ => exact hsub.elim
  | zero =>
    cases st with
    | none => trivial
    | some st0 =>
      rcases st0 with ⟨cur, runP, runM, qP, sumQ⟩
      rcases hinv with ⟨hcur, hnorm, hrun, hq, hdone, hzero, hsum⟩
      refine ⟨by omega, hnorm, hrun, hq, hdone, fun k hk1 hk2 => ?_, hsum⟩
      by_cases hkb : k < base
      · exact hzero k hk1 (by omega)
      · have h1 := (heq (k - base) (by omega)).symm
        rw [show base + (k - base) = k by omega, e4Sem_zero] at h1
        exact ⟨by unfold e4Pt; rw [h1], by unfold e4Df; rw [h1]⟩
  | node c0 c1 c2 c3 =>
    rcases hsub with ⟨hw0, hw1, hw2, hw3⟩
    by_cases hcut : s - 1 < base
    · rw [nat_blt_true' hcut]
      cases st with
      | none => trivial
      | some st0 =>
        rcases st0 with ⟨cur, runP, runM, qP, sumQ⟩
        rcases hinv with ⟨hcur, hnorm, hrun, hq, hdone, hzero, hsum⟩
        have hm : min (base + 4 * B) s = min base s := by omega
        exact ⟨by omega, hnorm, hrun, hq, hdone, fun k hk1 hk2 => hzero k hk1 (by omega), hsum⟩
    · rw [nat_blt_false' hcut]
      have hB : 4 ^ d = B := rfl
      have h0 : ∀ j < B, e4Sem d c0 j = e4Sem 4 tRoot (base + j) := fun j hj => by
        have := heq j (by omega); simp only [e4Sem, hB, hj, show j < 2 * B by omega, ↓reduceIte] at this; exact this
      have h1 : ∀ j < B, e4Sem d c1 j = e4Sem 4 tRoot (base + B + j) := fun j hj => by
        have := heq (B + j) (by omega); simp only [e4Sem, hB, show B + j < 2 * B by omega, show ¬(B + j < B) by omega, ↓reduceIte, Nat.add_sub_cancel_left] at this
        simpa [Nat.add_assoc] using this
      have h2 : ∀ j < B, e4Sem d c2 j = e4Sem 4 tRoot (base + 2 * B + j) := fun j hj => by
        have := heq (2 * B + j) (by omega); simp only [e4Sem, hB, show ¬(2 * B + j < 2 * B) by omega, show 2 * B + j < 3 * B by omega, ↓reduceIte, Nat.add_sub_cancel_left] at this
        simpa [Nat.add_assoc] using this
      have h3 : ∀ j < B, e4Sem d c3 j = e4Sem 4 tRoot (base + 3 * B + j) := fun j hj => by
        have := heq (3 * B + j) (by omega); simp only [e4Sem, hB, show ¬(3 * B + j < 2 * B) by omega, show ¬(3 * B + j < 3 * B) by omega, ↓reduceIte, Nat.add_sub_cancel_left] at this
        simpa [Nat.add_assoc] using this
      have s0 := hw base c0 st hw0 (by omega) h0 hinv
      have s1 := hw (base + B) c1 _ hw1 (by omega) h1 s0
      have s2 := hw (base + 2 * B) c2 _ hw2 (by omega) h2 (by simpa [Nat.add_assoc, show B + B = 2 * B by omega] using s1)
      have s3 := hw (base + 3 * B) c3 _ hw3 (by omega) h3 (by simpa [Nat.add_assoc, show 2 * B + B = 3 * B by omega] using s2)
      simpa [nat_add_eq, Nat.add_assoc, show 3 * B + B = 4 * B by omega] using s3

private lemma sweepE4_sound {s lllNat : Nat} (hs1 : 1 ≤ s) (hs255 : s ≤ 255) {t : E4Tree} (ht : t.WF 4)
    {u : Nat → ℝ} (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216)
    {outDot : Nat} (hchk : sweepE4 s lllNat t = some outDot) :
    -(e4LinVal s t u) ≤ (outDot : ℝ) / 16777216 := by
  have hw0 : ∀ base sub st, sub.WF 0 → base + 1 ≤ 256 →
      (∀ j < 1, e4Sem 0 sub j = e4Sem 4 t (base + j)) →
      SweepNonnegInv s lllNat t u base st → SweepNonnegInv s lllNat t u (base + 1) (walk0 (s - 1) base sub st) := by
    intro base sub st hwf hb heq hinv
    cases sub with
    | node _ _ _ _ => exact hwf.elim
    | zero =>
      cases st with
      | none => trivial
      | some st0 =>
        rcases st0 with ⟨cur, runP, runM, qP, sumQ⟩
        rcases hinv with ⟨hcur, hnorm, hrun, hq, hdone, hzero, hsum⟩
        refine ⟨by omega, hnorm, hrun, hq, hdone, fun k hk1 hk2 => ?_, hsum⟩
        by_cases hkb : k < base
        · exact hzero k hk1 (by omega)
        · have hke : k = base := by omega
          subst hke; have h1 := (heq 0 (by decide)).symm; simp [e4Sem] at h1
          exact ⟨by unfold e4Pt; rw [h1], by unfold e4Df; rw [h1]⟩
    | leaf pP pM dP dM =>
      have h1 := (heq 0 (by decide)).symm; simp [e4Sem] at h1
      exact stepEvt_sound hs1 hlll h1 hinv
  have hw1 : ∀ base sub st, sub.WF 1 → base + 4 ≤ 256 → (∀ j < 4, e4Sem 1 sub j = e4Sem 4 t (base + j)) →
      SweepNonnegInv s lllNat t u base st → SweepNonnegInv s lllNat t u (base + 4) (walk1 (s - 1) base sub st) :=
    fun base sub st hwf hb heq hinv => by simpa [walk1] using walk_step_sound (d := 0) (w := walk0) hw0 base sub st hwf hb heq hinv
  have hw2 : ∀ base sub st, sub.WF 2 → base + 16 ≤ 256 → (∀ j < 16, e4Sem 2 sub j = e4Sem 4 t (base + j)) →
      SweepNonnegInv s lllNat t u base st → SweepNonnegInv s lllNat t u (base + 16) (walk2 (s - 1) base sub st) :=
    fun base sub st hwf hb heq hinv => by simpa [walk2] using walk_step_sound (d := 1) (w := walk1) hw1 base sub st hwf hb heq hinv
  have hw3 : ∀ base sub st, sub.WF 3 → base + 64 ≤ 256 → (∀ j < 64, e4Sem 3 sub j = e4Sem 4 t (base + j)) →
      SweepNonnegInv s lllNat t u base st → SweepNonnegInv s lllNat t u (base + 64) (walk3 (s - 1) base sub st) :=
    fun base sub st hwf hb heq hinv => by simpa [walk3] using walk_step_sound (d := 2) (w := walk2) hw2 base sub st hwf hb heq hinv
  have hinit : SweepNonnegInv s lllNat t u 0 (some (0, 0, 0, 0, 0)) :=
    ⟨by omega, Or.inl rfl, fun _ => by simp, fun _ => by simp, fun h => by omega, fun _ _ h => by omega, by simp⟩
  have hw4 : SweepNonnegInv s lllNat t u 256 (walk4 (s - 1) t (some (0, 0, 0, 0, 0))) := by
    have h := walk_step_sound (d := 3) (w := walk3) hw3 0 t (some (0, 0, 0, 0, 0)) ht (by omega) (fun j _ => by simp) hinit
    cases t with
    | zero => simpa [walk4] using h
    | leaf _ _ _ _ => exact ht.elim
    | node c0 c1 c2 c3 =>
      have hnot : Nat.blt (s - 1) 0 = false := nat_blt_false' (by omega)
      simpa [walk4, hnot] using h
  unfold sweepE4 at hchk; simp only [nat_sub_eq] at hchk
  cases hres : walk4 (s - 1) t (some (0, 0, 0, 0, 0)) with
  | none => rw [hres] at hchk; simp at hchk
  | some st0 =>
    rw [hres] at hchk hw4; dsimp only [] at hchk; rcases st0 with ⟨cur, runP, runM, qP, sumQ⟩
    rcases hw4 with ⟨hcur, hnorm, hrun, hq, hdone, hzero, hsum⟩
    by_cases hle : cur ≤ s - 1
    · rw [Nat.ble_eq_true_of_le hle] at hchk; dsimp only [jumpEnd] at hchk
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hchk
      set L := s - 1 - cur
      cases hble : Nat.ble (L * runP) (qP + L * runM)
      · rw [hble] at hchk; simp at hchk
      · rw [hble] at hchk; dsimp only [] at hchk
        have hleG : L * runP ≤ qP + L * runM := Nat.le_of_ble_eq_true hble
        set qEnd := qP + L * runM - L * runP
        cases hbq : Nat.beq (qEnd + runM) runP
        · rw [hbq] at hchk; simp at hchk
        · rw [hbq] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
          have heq0 : qEnd + runM = runP := Nat.eq_of_beq_eq_true hbq
          obtain ⟨hrun_l, hq_l, hgap_le⟩ := nonneg_gap_bound hlll (cur := cur) (L := L) (by omega)
            (hrun (by omega)) (hq (by omega)) (fun x hx1 hx2 => hzero x hx1 (by omega)) hleG rfl
          have hcurL : cur + L = s - 1 := by omega
          rw [hcurL] at hrun_l hq_l hgap_le
          simp only [nat_div_eq, nat_mul_eq, nat_add_eq, nat_sub_eq] at hgap_le
          have hzLast := hzero (s - 1) (by omega) (by omega)
          have hsum0 : ∑ j ∈ Finset.range s, (-e4Coeff t j) = 0 := by
            rw [show s = (s - 1) + 1 by omega, Finset.sum_range_succ, hq_l]
            unfold e4Coeff; rw [hzLast.1, zero_add, Finset.sum_range_succ, hrun_l, hzLast.2, add_zero]
            omega
          have htele := abel_tele_neg hs1 (e4Coeff t) u hsum0
          change -(e4LinVal s t u) = ∑ k ∈ Finset.range (s - 1), (e4Q t k : ℝ) * (u k - u (k + 1)) at htele
          have hsp : Finset.range (s - 1) = Finset.range cur ∪ Finset.Ico cur (s - 1) := by ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range cur) (Finset.Ico cur (s - 1)) := Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hsp, Finset.sum_union hdisj] at htele
          rw [show min cur (s - 1) = cur by omega] at hsum
          cases hL0 : L.beq 0 <;> simp only [hL0] at hgap_le ⊢ <;> push_cast <;> linarith only [htele, hsum, hgap_le]
    · rw [nat_ble_false' hle] at hchk; simp only [Option.some.injEq, nat_mul_eq] at hchk; subst hchk
      have hcurs : cur = s := by omega
      have hsum0 := hdone hcurs
      have htele := abel_tele_neg hs1 (e4Coeff t) u hsum0
      change -(e4LinVal s t u) = ∑ k ∈ Finset.range (s - 1), (e4Q t k : ℝ) * (u k - u (k + 1)) at htele
      rw [show min cur (s - 1) = s - 1 by omega] at hsum
      push_cast; linarith


-- =====================================================================
-- 3B. O(nnz) Signed ADR Jump Sweep (`sweepE4ADR` with Δ² `mgnLll`) & `sweepE4Lam0`
-- =====================================================================

private def mgnLVal (m : E4Tree) (k : Nat) : Int :=
  ∑ i ∈ Finset.range (k + 1), e4Coeff m i

private lemma mgnLVal_zero (k : Nat) : mgnLVal .zero k = 0 := by
  unfold mgnLVal e4Coeff e4Pt e4Df
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [e4Sem_zero]

private lemma mgnLVal_add4 {m : E4Tree} (hm : m.WF 4) {idx : Nat} (hidx : idx < 256) (pP pM dP dM : Nat) :
    (e4Add4 m idx pP pM dP dM).WF 4 ∧
    ∀ k < 256, mgnLVal (e4Add4 m idx pP pM dP dM) k = mgnLVal m k +
      (if idx ≤ k then ((pP : Int) - (pM : Int)) + (((k + 1 - idx : Nat) : Int)) * ((dP : Int) - (dM : Int)) else 0) := by
  obtain ⟨hwf, hval⟩ := e4Add4_spec m idx pP pM dP dM hm hidx
  refine ⟨hwf, fun k hk => ?_⟩
  unfold mgnLVal
  have hc : ∀ i ∈ Finset.range (k + 1),
      e4Coeff (e4Add4 m idx pP pM dP dM) i = e4Coeff m i +
        (if i = idx then ((pP : Int) - (pM : Int)) else 0) +
        (if idx ≤ i then ((dP : Int) - (dM : Int)) else 0) := fun i hi => by
    have hik : i < k + 1 := Finset.mem_range.mp hi
    unfold e4Coeff e4Pt e4Df
    have hpt : (e4Sem 4 (e4Add4 m idx pP pM dP dM) i).1 =
        (e4Sem 4 m i).1 + (if i = idx then ((pP : Int) - (pM : Int)) else 0) := by
      rw [hval i (by omega)]; split_ifs <;> simp
    have hsum : ∑ r ∈ Finset.range (i + 1), (e4Sem 4 (e4Add4 m idx pP pM dP dM) r).2 =
        (∑ r ∈ Finset.range (i + 1), (e4Sem 4 m r).2) +
        (if idx ≤ i then ((dP : Int) - (dM : Int)) else 0) := by
      have hr : ∀ r ∈ Finset.range (i + 1),
          (e4Sem 4 (e4Add4 m idx pP pM dP dM) r).2 =
          (e4Sem 4 m r).2 + (if r = idx then ((dP : Int) - (dM : Int)) else 0) := fun r hr' => by
        rw [hval r (by have := Finset.mem_range.mp hr'; omega)]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hr, Finset.sum_add_distrib]
      congr 1
      by_cases h : idx ≤ i
      · rw [if_pos h, Finset.sum_eq_single idx] <;> [simp; (intro r _ hne; simp [hne]); (intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot)]
      · rw [if_neg h]; exact Finset.sum_eq_zero fun r hr' => by have := Finset.mem_range.mp hr'; simp [show r ≠ idx by omega]
    rw [hpt, hsum]; ring
  rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hp : ∑ i ∈ Finset.range (k + 1), (if i = idx then ((pP : Int) - (pM : Int)) else 0) =
      if idx ≤ k then ((pP : Int) - (pM : Int)) else 0 := by
    by_cases h : idx ≤ k
    · rw [if_pos h, Finset.sum_eq_single idx] <;> [simp; (intro i _ hne; simp [hne]); (intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot)]
    · rw [if_neg h]; exact Finset.sum_eq_zero fun i hi => by have := Finset.mem_range.mp hi; simp [show i ≠ idx by omega]
  have hd : ∑ i ∈ Finset.range (k + 1), (if idx ≤ i then ((dP : Int) - (dM : Int)) else 0) =
      if idx ≤ k then (((k + 1 - idx : Nat) : Int)) * ((dP : Int) - (dM : Int)) else 0 := by
    by_cases h : idx ≤ k
    · rw [if_pos h, ← Finset.sum_subset (s₁ := Finset.Ico idx (k + 1)) (by intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)]
      · rw [Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_Ico.mp hi).1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      · intro i hi hnot; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico] at hnot; rw [if_neg (by omega)]
    · rw [if_neg h]; exact Finset.sum_eq_zero fun i hi => by have := Finset.mem_range.mp hi; rw [if_neg (by omega)]
  rw [hp, hd]; split_ifs <;> ring

def addRampP (m : E4Tree) (lo L firstVal lastVal stepP stepM : Nat) : E4Tree :=
  let m1 := e4Add4 m lo firstVal 0 0 0
  match Nat.beq L 1 with
  | true => e4Add4 m1 (Nat.add lo 1) 0 firstVal 0 0
  | false =>
      let m2 := e4Add4 m1 (Nat.add lo 1) 0 0 stepP stepM
      e4Add4 m2 (Nat.add lo L) 0 lastVal stepM stepP

def addRampM (m : E4Tree) (lo L firstVal lastVal stepP stepM : Nat) : E4Tree :=
  let m1 := e4Add4 m lo 0 firstVal 0 0
  match Nat.beq L 1 with
  | true => e4Add4 m1 (Nat.add lo 1) firstVal 0 0 0
  | false =>
      let m2 := e4Add4 m1 (Nat.add lo 1) 0 0 stepM stepP
      e4Add4 m2 (Nat.add lo L) lastVal 0 stepP stepM

private lemma addRampP_spec {m : E4Tree} (hm : m.WF 4) {lo L firstVal lastVal stepP stepM : Nat}
    (hL : 1 ≤ L) (hhi : lo + L < 256)
    (hlast : (lastVal : Int) = (firstVal : Int) + ((L - 1 : Nat) : Int) * ((stepP : Int) - (stepM : Int))) :
    (addRampP m lo L firstVal lastVal stepP stepM).WF 4 ∧
    ∀ k < 256, mgnLVal (addRampP m lo L firstVal lastVal stepP stepM) k = mgnLVal m k +
      (if lo ≤ k ∧ k < lo + L then (firstVal : Int) + ((k - lo : Nat) : Int) * ((stepP : Int) - (stepM : Int)) else 0) := by
  unfold addRampP
  obtain ⟨hw1, hv1⟩ := mgnLVal_add4 hm (idx := lo) (by omega) firstVal 0 0 0
  by_cases hL1 : L = 1
  · subst hL1; simp only [Nat.beq_refl, nat_add_eq]
    obtain ⟨hw2, hv2⟩ := mgnLVal_add4 hw1 (idx := lo + 1) (by omega) 0 firstVal 0 0
    refine ⟨hw2, fun k hk => ?_⟩
    rw [hv2 k hk, hv1 k hk]
    by_cases h1 : lo ≤ k <;> by_cases h2 : k < lo + 1
    · have hke : k = lo := by omega
      subst k; simp [show ¬(lo + 1 ≤ lo) by omega]
    · simp [h1, h2, show lo + 1 ≤ k by omega]
    · simp [h1, h2, show ¬(lo + 1 ≤ k) by omega]
    · omega
  · rw [nat_beq_false' hL1]; simp only [nat_add_eq]
    obtain ⟨hw2, hv2⟩ := mgnLVal_add4 hw1 (idx := lo + 1) (by omega) 0 0 stepP stepM
    obtain ⟨hw3, hv3⟩ := mgnLVal_add4 hw2 (idx := lo + L) hhi 0 lastVal stepM stepP
    refine ⟨hw3, fun k hk => ?_⟩
    rw [hv3 k hk, hv2 k hk, hv1 k hk]
    by_cases h1 : k < lo
    · simp [show ¬(lo ≤ k) by omega, show ¬(lo + 1 ≤ k) by omega, show ¬(lo + L ≤ k) by omega]
    · by_cases h2 : k < lo + L
      · by_cases h3 : k = lo
        · subst k; simp [show lo < lo + L by omega, show ¬(lo + 1 ≤ lo) by omega, show ¬(lo + L ≤ lo) by omega]
        · simp only [show lo ≤ k by omega, h2, and_self, ↓reduceIte, show lo + 1 ≤ k by omega, show ¬(lo + L ≤ k) by omega]
          rw [show k + 1 - (lo + 1) = k - lo by omega]; ring
      · simp only [show lo ≤ k by omega, h2, and_false, ↓reduceIte, show lo + 1 ≤ k by omega, show lo + L ≤ k by omega]
        have heq1 : ((k + 1 - (lo + 1) : Nat) : Int) = ((L - 1 : Nat) : Int) + ((k + 1 - (lo + L) : Nat) : Int) := by omega
        rw [heq1, hlast]; ring

private lemma addRampM_spec {m : E4Tree} (hm : m.WF 4) {lo L firstVal lastVal stepP stepM : Nat}
    (hL : 1 ≤ L) (hhi : lo + L < 256)
    (hlast : (lastVal : Int) = (firstVal : Int) + ((L - 1 : Nat) : Int) * ((stepP : Int) - (stepM : Int))) :
    (addRampM m lo L firstVal lastVal stepP stepM).WF 4 ∧
    ∀ k < 256, mgnLVal (addRampM m lo L firstVal lastVal stepP stepM) k = mgnLVal m k -
      (if lo ≤ k ∧ k < lo + L then (firstVal : Int) + ((k - lo : Nat) : Int) * ((stepP : Int) - (stepM : Int)) else 0) := by
  unfold addRampM
  obtain ⟨hw1, hv1⟩ := mgnLVal_add4 hm (idx := lo) (by omega) 0 firstVal 0 0
  by_cases hL1 : L = 1
  · subst hL1; simp only [Nat.beq_refl, nat_add_eq]
    obtain ⟨hw2, hv2⟩ := mgnLVal_add4 hw1 (idx := lo + 1) (by omega) firstVal 0 0 0
    refine ⟨hw2, fun k hk => ?_⟩
    rw [hv2 k hk, hv1 k hk]
    by_cases h1 : lo ≤ k <;> by_cases h2 : k < lo + 1
    · have hke : k = lo := by omega
      subst k; simp [show ¬(lo + 1 ≤ lo) by omega]; ring
    · simp [h1, h2, show lo + 1 ≤ k by omega]
    · simp [h1, h2, show ¬(lo + 1 ≤ k) by omega]
    · omega
  · rw [nat_beq_false' hL1]; simp only [nat_add_eq]
    obtain ⟨hw2, hv2⟩ := mgnLVal_add4 hw1 (idx := lo + 1) (by omega) 0 0 stepM stepP
    obtain ⟨hw3, hv3⟩ := mgnLVal_add4 hw2 (idx := lo + L) hhi lastVal 0 stepP stepM
    refine ⟨hw3, fun k hk => ?_⟩
    rw [hv3 k hk, hv2 k hk, hv1 k hk]
    by_cases h1 : k < lo
    · simp [show ¬(lo ≤ k) by omega, show ¬(lo + 1 ≤ k) by omega, show ¬(lo + L ≤ k) by omega]
    · by_cases h2 : k < lo + L
      · by_cases h3 : k = lo
        · subst k; simp [show lo < lo + L by omega, show ¬(lo + 1 ≤ lo) by omega, show ¬(lo + L ≤ lo) by omega]; ring
        · simp only [show lo ≤ k by omega, h2, and_self, ↓reduceIte, show lo + 1 ≤ k by omega, show ¬(lo + L ≤ k) by omega]
          rw [show k + 1 - (lo + 1) = k - lo by omega]; ring
      · simp only [show lo ≤ k by omega, h2, and_false, ↓reduceIte, show lo + 1 ≤ k by omega, show lo + L ≤ k by omega]
        have heq1 : ((k + 1 - (lo + 1) : Nat) : Int) = ((L - 1 : Nat) : Int) + ((k + 1 - (lo + L) : Nat) : Int) := by omega
        rw [heq1, hlast]; ring

structure ADRState where
  cur  : Nat
  runP : Nat
  runM : Nat
  qP   : Nat
  qM   : Nat
  dotP : Nat
  dotM : Nat
  mgnL : E4Tree

def jumpSignedGap (lllNat a24 b24 cur L runP runM qP qM dotP dotM : Nat) (mgnL : E4Tree) :
    Nat × Nat × Nat × Nat × E4Tree :=
  match Nat.beq L 0 with
  | true => (qP, qM, dotP, dotM, mgnL)
  | false =>
      let q1RawP := Nat.add qP runM
      let q1RawM := Nat.add qM runP
      let (q1P, q1M) := match Nat.ble q1RawM q1RawP with
        | true => (Nat.sub q1RawP q1RawM, 0) | false => (0, Nat.sub q1RawM q1RawP)
      let qERawP := Nat.add qP (Nat.mul L runM)
      let qERawM := Nat.add qM (Nat.mul L runP)
      let (qEP, qEM) := match Nat.ble qERawM qERawP with
        | true => (Nat.sub qERawP qERawM, 0) | false => (0, Nat.sub qERawM qERawP)
      match Nat.beq q1M 0 && Nat.beq qEM 0 with
      | true =>
          let sumP := Nat.div (Nat.mul L (Nat.add q1P qEP)) 2
          let dotP' := Nat.add dotP (Nat.mul sumP lllNat)
          let mgnL' := match Nat.beq a24 0 with
            | true => mgnL
            | false => addRampP mgnL cur L (Nat.mul a24 q1P) (Nat.mul a24 qEP) (Nat.mul a24 runM) (Nat.mul a24 runP)
          (qEP, qEM, dotP', dotM, mgnL')
      | false =>
          match Nat.beq q1P 0 && Nat.beq qEP 0 with
          | true =>
              let sumM := Nat.div (Nat.mul L (Nat.add q1M qEM)) 2
              let dotM' := Nat.add dotM (Nat.mul sumM lllNat)
              let mgnL' := match Nat.beq b24 0 with
                | true => mgnL
                | false => addRampM mgnL cur L (Nat.mul b24 q1M) (Nat.mul b24 qEM) (Nat.mul b24 runP) (Nat.mul b24 runM)
              (qEP, qEM, dotP, dotM', mgnL')
          | false =>
              match Nat.beq q1M 0 with
              | true =>
                  let L1 := Nat.add (Nat.div q1P runP) 1
                  let pLast := Nat.mod q1P runP
                  let sumP := Nat.div (Nat.mul L1 (Nat.add q1P pLast)) 2
                  let dotP' := Nat.add dotP (Nat.mul sumP lllNat)
                  let mgnL1 := match Nat.beq a24 0 with
                    | true => mgnL
                    | false => addRampP mgnL cur L1 (Nat.mul a24 q1P) (Nat.mul a24 pLast) 0 (Nat.mul a24 runP)
                  let L2 := Nat.sub L L1
                  let nFirst := Nat.sub runP pLast
                  let sumM := Nat.div (Nat.mul L2 (Nat.add nFirst qEM)) 2
                  let dotM' := Nat.add dotM (Nat.mul sumM lllNat)
                  let mgnL2 := match Nat.beq b24 0 with
                    | true => mgnL1
                    | false => addRampM mgnL1 (Nat.add cur L1) L2 (Nat.mul b24 nFirst) (Nat.mul b24 qEM) (Nat.mul b24 runP) 0
                  (qEP, qEM, dotP', dotM', mgnL2)
              | false =>
                  let L1 := Nat.add (Nat.div q1M runM) 1
                  let nLast := Nat.mod q1M runM
                  let sumM := Nat.div (Nat.mul L1 (Nat.add q1M nLast)) 2
                  let dotM' := Nat.add dotM (Nat.mul sumM lllNat)
                  let mgnL1 := match Nat.beq b24 0 with
                    | true => mgnL
                    | false => addRampM mgnL cur L1 (Nat.mul b24 q1M) (Nat.mul b24 nLast) 0 (Nat.mul b24 runM)
                  let L2 := Nat.sub L L1
                  let pFirst := Nat.sub runM nLast
                  let sumP := Nat.div (Nat.mul L2 (Nat.add pFirst qEP)) 2
                  let dotP' := Nat.add dotP (Nat.mul sumP lllNat)
                  let mgnL2 := match Nat.beq a24 0 with
                    | true => mgnL1
                    | false => addRampP mgnL1 (Nat.add cur L1) L2 (Nat.mul a24 pFirst) (Nat.mul a24 qEP) (Nat.mul a24 runM) 0
                  (qEP, qEM, dotP', dotM', mgnL2)

def stepADR (last lllNat a24 b24 k pP pM dP dM : Nat) (stOpt : Option ADRState) : Option ADRState :=
  match stOpt with
  | none => none
  | some st =>
      match Nat.blt last k with
      | true => some st
      | false =>
          let L := Nat.sub k st.cur
          let (qBP, qBM, dotP1, dotM1, mgnL1) :=
            jumpSignedGap lllNat a24 b24 st.cur L st.runP st.runM st.qP st.qM st.dotP st.dotM st.mgnL
          let rP1 := Nat.add st.runP dP
          let rM1 := Nat.add st.runM dM
          let (runP', runM') := match Nat.ble rM1 rP1 with
            | true => (Nat.sub rP1 rM1, 0) | false => (0, Nat.sub rM1 rP1)
          let qAtRawP := Nat.add (Nat.add qBP pM) runM'
          let qAtRawM := Nat.add (Nat.add qBM pP) runP'
          let (qAtP, qAtM) := match Nat.ble qAtRawM qAtRawP with
            | true => (Nat.sub qAtRawP qAtRawM, 0) | false => (0, Nat.sub qAtRawM qAtRawP)
          match Nat.beq k last with
          | true =>
              match Nat.beq qAtP qAtM with
              | true => some ⟨Nat.add last 1, 0, 0, 0, 0, dotP1, dotM1, mgnL1⟩
              | false => none
          | false =>
              match Nat.beq qAtM 0 with
              | true =>
                  let dotP2 := Nat.add dotP1 (Nat.mul qAtP lllNat)
                  let mgnL2 := match Nat.beq a24 0 || Nat.beq qAtP 0 with
                    | true => mgnL1
                    | false =>
                        let v := Nat.mul a24 qAtP
                        e4Add4 (e4Add4 mgnL1 k v 0 0 0) (Nat.add k 1) 0 v 0 0
                  some ⟨Nat.add k 1, runP', runM', qAtP, 0, dotP2, dotM1, mgnL2⟩
              | false =>
                  let dotM2 := Nat.add dotM1 (Nat.mul qAtM lllNat)
                  let mgnL2 := match Nat.beq b24 0 with
                    | true => mgnL1
                    | false =>
                        let v := Nat.mul b24 qAtM
                        e4Add4 (e4Add4 mgnL1 k 0 v 0 0) (Nat.add k 1) v 0 0 0
                  some ⟨Nat.add k 1, runP', runM', 0, qAtM, dotP1, dotM2, mgnL2⟩

def wA0 (last lllNat a24 b24 base : Nat) (t : E4Tree) (st : Option ADRState) :=
  match t with | .leaf pP pM dP dM => stepADR last lllNat a24 b24 base pP pM dP dM st | _ => st
def wA1 (last lllNat a24 b24 base : Nat) (t : E4Tree) (st : Option ADRState) :=
  match t with | .node c0 c1 c2 c3 => (match Nat.blt last base with | true => st | false => wA0 last lllNat a24 b24 (Nat.add base 3) c3 (wA0 last lllNat a24 b24 (Nat.add base 2) c2 (wA0 last lllNat a24 b24 (Nat.add base 1) c1 (wA0 last lllNat a24 b24 base c0 st)))) | _ => st
def wA2 (last lllNat a24 b24 base : Nat) (t : E4Tree) (st : Option ADRState) :=
  match t with | .node c0 c1 c2 c3 => (match Nat.blt last base with | true => st | false => wA1 last lllNat a24 b24 (Nat.add base 12) c3 (wA1 last lllNat a24 b24 (Nat.add base 8) c2 (wA1 last lllNat a24 b24 (Nat.add base 4) c1 (wA1 last lllNat a24 b24 base c0 st)))) | _ => st
def wA3 (last lllNat a24 b24 base : Nat) (t : E4Tree) (st : Option ADRState) :=
  match t with | .node c0 c1 c2 c3 => (match Nat.blt last base with | true => st | false => wA2 last lllNat a24 b24 (Nat.add base 48) c3 (wA2 last lllNat a24 b24 (Nat.add base 32) c2 (wA2 last lllNat a24 b24 (Nat.add base 16) c1 (wA2 last lllNat a24 b24 base c0 st)))) | _ => st
def wA4 (last lllNat a24 b24 : Nat) (t : E4Tree) (st : Option ADRState) :=
  match t with | .node c0 c1 c2 c3 => wA3 last lllNat a24 b24 192 c3 (wA3 last lllNat a24 b24 128 c2 (wA3 last lllNat a24 b24 64 c1 (wA3 last lllNat a24 b24 0 c0 st))) | _ => st

def sweepE4ADR (s lllNat a24 b24 : Nat) (t : E4Tree) (dotP dotM : Nat) (mgnL : E4Tree) :
    Option (Nat × Nat × E4Tree) :=
  let last := Nat.sub s 1
  match wA4 last lllNat a24 b24 t (some ⟨0, 0, 0, 0, 0, dotP, dotM, mgnL⟩) with
  | none => none
  | some st =>
      match Nat.ble st.cur last with
      | false => some (st.dotP, st.dotM, st.mgnL)
      | true =>
          let L := Nat.sub last st.cur
          let (qBP, qBM, dotP1, dotM1, mgnL1) :=
            jumpSignedGap lllNat a24 b24 st.cur L st.runP st.runM st.qP st.qM st.dotP st.dotM st.mgnL
          match Nat.beq (Nat.add qBP st.runM) (Nat.add qBM st.runP) with
          | true => some (dotP1, dotM1, mgnL1)
          | false => none

private lemma pos_seg_sound {s lllNat a24 cur L firstVal lastVal stepP stepM : Nat}
    {t m : E4Tree} {u : Nat → ℝ} {g : ℝ}
    (hs255 : s ≤ 255) (hL : 1 ≤ L) (hbound : cur + L ≤ s - 1) (hm : m.WF 4)
    (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216)
    (hgLo : (a24 : ℝ) ≤ 16777216 * g)
    (hq_eq : ∀ i < L, e4Q t (cur + i) = (firstVal : Int) + (i : Int) * ((stepP : Int) - (stepM : Int)))
    (hq_nn : ∀ i < L, 0 ≤ e4Q t (cur + i))
    (hlast : (lastVal : Int) = (firstVal : Int) + ((L - 1 : Nat) : Int) * ((stepP : Int) - (stepM : Int))) :
    let sumP := Nat.div (Nat.mul L (Nat.add firstVal lastVal)) 2
    let m' := match Nat.beq a24 0 with
      | true => m
      | false => addRampP m cur L (Nat.mul a24 firstVal) (Nat.mul a24 lastVal) (Nat.mul a24 stepP) (Nat.mul a24 stepM)
    m'.WF 4 ∧
    (sumP : Int) = ∑ k ∈ Finset.Ico cur (cur + L), e4Q t k ∧
    (∑ k ∈ Finset.range (s - 1), ((mgnLVal m' k - mgnLVal m k : Int) : ℝ) * lllSlackR lllNat u k) / 16777216 ≤
      g * (∑ k ∈ Finset.Ico cur (cur + L), (e4Q t k : ℝ) * lllSlackR lllNat u k) := by
  dsimp only []
  have hsum_eq : ((Nat.div (Nat.mul L (Nat.add firstVal lastVal)) 2 : Nat) : Int) =
      ∑ k ∈ Finset.Ico cur (cur + L), e4Q t k := by
    rw [sum_arith_nat_div2 hL hlast, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i hi => (hq_eq i (Finset.mem_range.mp hi)).symm
  have hm_spec :
      let m' := match Nat.beq a24 0 with
        | true => m
        | false => addRampP m cur L (Nat.mul a24 firstVal) (Nat.mul a24 lastVal) (Nat.mul a24 stepP) (Nat.mul a24 stepM)
      m'.WF 4 ∧ ∀ k < s - 1, mgnLVal m' k - mgnLVal m k =
        if cur ≤ k ∧ k < cur + L then (a24 : Int) * e4Q t k else 0 := by
    dsimp only []
    by_cases ha0 : a24 = 0
    · rw [ha0]; simp [hm]
    · rw [nat_beq_false' ha0]
      have hlastA : ((a24 * lastVal : Nat) : Int) = ((a24 * firstVal : Nat) : Int) +
          ((L - 1 : Nat) : Int) * (((a24 * stepP : Nat) : Int) - ((a24 * stepM : Nat) : Int)) := by
        push_cast; rw [hlast]; ring
      obtain ⟨hw, hv⟩ := addRampP_spec hm (lo := cur) hL (by omega) hlastA
      refine ⟨hw, fun k hk => ?_⟩
      simp only [nat_mul_eq]; rw [hv k (by omega)]
      by_cases h1 : cur ≤ k ∧ k < cur + L
      · rw [if_pos h1, if_pos h1]
        have hq := hq_eq (k - cur) (by omega)
        rw [show cur + (k - cur) = k by omega] at hq
        rw [hq]; push_cast; ring
      · simp [h1]
  refine ⟨hm_spec.1, hsum_eq, ?_⟩
  have hdiff_sum :
      ∑ k ∈ Finset.range (s - 1), ((mgnLVal (match Nat.beq a24 0 with | true => m | false => addRampP m cur L (Nat.mul a24 firstVal) (Nat.mul a24 lastVal) (Nat.mul a24 stepP) (Nat.mul a24 stepM)) k - mgnLVal m k : Int) : ℝ) * lllSlackR lllNat u k =
      ∑ k ∈ Finset.Ico cur (cur + L), ((a24 : ℝ) * (e4Q t k : ℝ)) * lllSlackR lllNat u k := by
    rw [Finset.sum_congr rfl fun k hk => by rw [hm_spec.2 k (Finset.mem_range.mp hk)]]
    rw [← Finset.sum_subset (s₁ := Finset.Ico cur (cur + L)) (by intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)]
    · exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2]
    · intro k _ hnot; simp only [Finset.mem_Ico] at hnot; simp [hnot]
  rw [hdiff_sum, div_le_iff₀ (by norm_num : (0 : ℝ) < 16777216)]
  have hmul : g * (∑ k ∈ Finset.Ico cur (cur + L), (e4Q t k : ℝ) * lllSlackR lllNat u k) * 16777216 =
      ∑ k ∈ Finset.Ico cur (cur + L), (16777216 * g) * ((e4Q t k : ℝ) * lllSlackR lllNat u k) := by
    rw [← Finset.mul_sum]; ring
  rw [hmul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 := (Finset.mem_Ico.mp hk).1
  have hk2 := (Finset.mem_Ico.mp hk).2
  have hqnn : (0 : ℝ) ≤ (e4Q t k : ℝ) := by
    have := hq_nn (k - cur) (by omega); rw [show cur + (k - cur) = k by omega] at this; exact_mod_cast this
  have hsknn : 0 ≤ lllSlackR lllNat u k := by unfold lllSlackR; linarith [hlll k (by omega)]
  have := mul_le_mul_of_nonneg_right hgLo (mul_nonneg hqnn hsknn)
  linarith

private lemma neg_seg_sound {s lllNat b24 cur L firstVal lastVal stepP stepM : Nat}
    {t m : E4Tree} {u : Nat → ℝ} {g : ℝ}
    (hs255 : s ≤ 255) (hL : 1 ≤ L) (hbound : cur + L ≤ s - 1) (hm : m.WF 4)
    (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216)
    (hgHi : 16777216 * g ≤ (b24 : ℝ))
    (hq_eq : ∀ i < L, -e4Q t (cur + i) = (firstVal : Int) + (i : Int) * ((stepP : Int) - (stepM : Int)))
    (hq_np : ∀ i < L, e4Q t (cur + i) ≤ 0)
    (hlast : (lastVal : Int) = (firstVal : Int) + ((L - 1 : Nat) : Int) * ((stepP : Int) - (stepM : Int))) :
    let sumM := Nat.div (Nat.mul L (Nat.add firstVal lastVal)) 2
    let m' := match Nat.beq b24 0 with
      | true => m
      | false => addRampM m cur L (Nat.mul b24 firstVal) (Nat.mul b24 lastVal) (Nat.mul b24 stepP) (Nat.mul b24 stepM)
    m'.WF 4 ∧
    -(sumM : Int) = ∑ k ∈ Finset.Ico cur (cur + L), e4Q t k ∧
    (∑ k ∈ Finset.range (s - 1), ((mgnLVal m' k - mgnLVal m k : Int) : ℝ) * lllSlackR lllNat u k) / 16777216 ≤
      g * (∑ k ∈ Finset.Ico cur (cur + L), (e4Q t k : ℝ) * lllSlackR lllNat u k) := by
  dsimp only []
  have hsum_eq : -((Nat.div (Nat.mul L (Nat.add firstVal lastVal)) 2 : Nat) : Int) =
      ∑ k ∈ Finset.Ico cur (cur + L), e4Q t k := by
    have h1 := sum_arith_nat_div2 hL hlast
    have h2 : ∑ i ∈ Finset.range L, ((firstVal : Int) + (i : Int) * ((stepP : Int) - (stepM : Int))) =
        -(∑ k ∈ Finset.Ico cur (cur + L), e4Q t k) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => (hq_eq i (Finset.mem_range.mp hi)).symm
    linarith
  have hm_spec :
      let m' := match Nat.beq b24 0 with
        | true => m
        | false => addRampM m cur L (Nat.mul b24 firstVal) (Nat.mul b24 lastVal) (Nat.mul b24 stepP) (Nat.mul b24 stepM)
      m'.WF 4 ∧ ∀ k < s - 1, mgnLVal m' k - mgnLVal m k =
        if cur ≤ k ∧ k < cur + L then (b24 : Int) * e4Q t k else 0 := by
    dsimp only []
    by_cases hb0 : b24 = 0
    · rw [hb0]; simp [hm]
    · rw [nat_beq_false' hb0]
      have hlastB : ((b24 * lastVal : Nat) : Int) = ((b24 * firstVal : Nat) : Int) +
          ((L - 1 : Nat) : Int) * (((b24 * stepP : Nat) : Int) - ((b24 * stepM : Nat) : Int)) := by
        push_cast; rw [hlast]; ring
      obtain ⟨hw, hv⟩ := addRampM_spec hm (lo := cur) hL (by omega) hlastB
      refine ⟨hw, fun k hk => ?_⟩
      simp only [nat_mul_eq]; rw [hv k (by omega)]
      by_cases h1 : cur ≤ k ∧ k < cur + L
      · rw [if_pos h1, if_pos h1]
        have hq := hq_eq (k - cur) (by omega)
        rw [show cur + (k - cur) = k by omega] at hq
        have hq' : ((firstVal : Int) + ((k - cur : Nat) : Int) * ((stepP : Int) - (stepM : Int))) = -e4Q t k := hq.symm
        push_cast; linarith [congrArg (fun x => (b24 : Int) * x) hq']
      · simp [h1]
  refine ⟨hm_spec.1, hsum_eq, ?_⟩
  have hdiff_sum :
      ∑ k ∈ Finset.range (s - 1), ((mgnLVal (match Nat.beq b24 0 with | true => m | false => addRampM m cur L (Nat.mul b24 firstVal) (Nat.mul b24 lastVal) (Nat.mul b24 stepP) (Nat.mul b24 stepM)) k - mgnLVal m k : Int) : ℝ) * lllSlackR lllNat u k =
      ∑ k ∈ Finset.Ico cur (cur + L), ((b24 : ℝ) * (e4Q t k : ℝ)) * lllSlackR lllNat u k := by
    rw [Finset.sum_congr rfl fun k hk => by rw [hm_spec.2 k (Finset.mem_range.mp hk)]]
    rw [← Finset.sum_subset (s₁ := Finset.Ico cur (cur + L)) (by intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)]
    · exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2]
    · intro k _ hnot; simp only [Finset.mem_Ico] at hnot; simp [hnot]
  rw [hdiff_sum, div_le_iff₀ (by norm_num : (0 : ℝ) < 16777216)]
  have hmul : g * (∑ k ∈ Finset.Ico cur (cur + L), (e4Q t k : ℝ) * lllSlackR lllNat u k) * 16777216 =
      ∑ k ∈ Finset.Ico cur (cur + L), (16777216 * g) * ((e4Q t k : ℝ) * lllSlackR lllNat u k) := by
    rw [← Finset.mul_sum]; ring
  rw [hmul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 := (Finset.mem_Ico.mp hk).1
  have hk2 := (Finset.mem_Ico.mp hk).2
  have hqnp : (0 : ℝ) ≤ -(e4Q t k : ℝ) := by
    have := hq_np (k - cur) (by omega); rw [show cur + (k - cur) = k by omega] at this
    have : (e4Q t k : ℝ) ≤ 0 := by exact_mod_cast this
    linarith
  have hsknn : 0 ≤ lllSlackR lllNat u k := by unfold lllSlackR; linarith [hlll k (by omega)]
  have := mul_le_mul_of_nonneg_right hgHi (mul_nonneg hqnp hsknn)
  linarith

private lemma jumpSignedGap_sound {s lllNat a24 b24 cur L runP runM qP qM dotP dotM : Nat}
    {t mgnL : E4Tree} {u : Nat → ℝ} {g : ℝ}
    (hs255 : s ≤ 255) (hbound : cur + L ≤ s - 1) (hm : mgnL.WF 4)
    (hnormR : runP = 0 ∨ runM = 0) (hnormQ : qP = 0 ∨ qM = 0)
    (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216)
    (hgLo : (a24 : ℝ) ≤ 16777216 * g) (hgHi : 16777216 * g ≤ (b24 : ℝ))
    (hrun : (runP : Int) - (runM : Int) = ∑ r ∈ Finset.range cur, e4Df t r)
    (hq : (qP : Int) - (qM : Int) = ∑ j ∈ Finset.range cur, (-e4Coeff t j))
    (hzero : ∀ k, cur ≤ k → k < cur + L → e4Pt t k = 0 ∧ e4Df t k = 0) :
    let res := jumpSignedGap lllNat a24 b24 cur L runP runM qP qM dotP dotM mgnL
    res.2.2.2.2.WF 4 ∧
    (res.1 = 0 ∨ res.2.1 = 0) ∧
    (∑ r ∈ Finset.range (cur + L), e4Df t r) = (runP : Int) - (runM : Int) ∧
    (res.1 : Int) - (res.2.1 : Int) = ∑ j ∈ Finset.range (cur + L), (-e4Coeff t j) ∧
    ((res.2.2.1 : Int) - (res.2.2.2.1 : Int)) - ((dotP : Int) - (dotM : Int)) =
      (∑ k ∈ Finset.Ico cur (cur + L), e4Q t k) * (lllNat : Int) ∧
    (∑ k ∈ Finset.range (s - 1), ((mgnLVal res.2.2.2.2 k - mgnLVal mgnL k : Int) : ℝ) * lllSlackR lllNat u k) / 16777216 ≤
      g * (∑ k ∈ Finset.Ico cur (cur + L), (e4Q t k : ℝ) * lllSlackR lllNat u k) := by
  dsimp only []
  set d : Int := (runM : Int) - (runP : Int)
  have hg := e4Q_zero_gap (t := t) (cur := cur) (L := L) (run := (runP : Int) - (runM : Int)) (d := d) hrun hzero (by dsimp [d]; ring)
  by_cases hL0 : L = 0
  · subst hL0; unfold jumpSignedGap
    refine ⟨hm, hnormQ, by simpa using hrun.symm, by simpa using hq, by simp, by simp⟩
  · unfold jumpSignedGap; rw [nat_beq_false' hL0]; dsimp only []
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
    have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
    have hq1N := norm_pair_eq (qP + runM) (qM + runP)
    have hqEN := norm_pair_eq (qP + L * runM) (qM + L * runP)
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hq1N hqEN
    set q1 := match Nat.ble (qM + runP) (qP + runM) with
      | true => (qP + runM - (qM + runP), 0) | false => (0, qM + runP - (qP + runM))
    set qE := match Nat.ble (qM + L * runP) (qP + L * runM) with
      | true => (qP + L * runM - (qM + L * runP), 0)
      | false => (0, qM + L * runP - (qP + L * runM))
    have hq1_val : (q1.1 : Int) - (q1.2 : Int) = ((qP : Int) - (qM : Int)) + d := by
      have h1 := hq1N.1; dsimp [q1, d] at h1 ⊢; push_cast at h1; linarith
    have hqE_val : (qE.1 : Int) - (qE.2 : Int) = ((qP : Int) - (qM : Int)) + (L : Int) * d := by
      have h1 := hqEN.1; dsimp [qE, d] at h1 ⊢; push_cast at h1; linarith
    have hqE_sum : (qE.1 : Int) - (qE.2 : Int) = ∑ j ∈ Finset.range (cur + L), (-e4Coeff t j) := by
      rw [(hg L le_rfl).2, ← hq, hqE_val]
    have hq_i : ∀ i < L, e4Q t (cur + i) = ((q1.1 : Int) - (q1.2 : Int)) + (i : Int) * d := fun i hi => by
      unfold e4Q; rw [show cur + i + 1 = cur + (i + 1) by omega, (hg (i + 1) (by omega)).2, ← hq, hq1_val]
      push_cast; ring
    have hqE_from_q1 : (qE.1 : Int) - (qE.2 : Int) = ((q1.1 : Int) - (q1.2 : Int)) + ((L - 1 : Nat) : Int) * d := by
      rw [hqE_val, hq1_val]; have : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
      rw [this]; ring
    -- Case 1: both ≥ 0
    by_cases hc1 : q1.2 = 0 ∧ qE.2 = 0
    · rw [show (Nat.beq q1.2 0 && Nat.beq qE.2 0) = true by rw [hc1.1, hc1.2]; rfl]; dsimp only []
      have hlast : (qE.1 : Int) = (q1.1 : Int) + ((L - 1 : Nat) : Int) * ((runM : Int) - (runP : Int)) := by
        rw [hc1.1, hc1.2] at hqE_from_q1; simpa [d] using hqE_from_q1
      have hqi : ∀ i < L, e4Q t (cur + i) = (q1.1 : Int) + (i : Int) * ((runM : Int) - (runP : Int)) := fun i hi => by
        rw [hq_i i hi, hc1.1]; simp [d]
      have hqnn : ∀ i < L, 0 ≤ e4Q t (cur + i) := fun i hi => by
        rw [hqi i hi]
        by_cases hd0 : 0 ≤ (runM : Int) - (runP : Int)
        · exact add_nonneg (Int.natCast_nonneg _) (mul_nonneg (Int.natCast_nonneg _) hd0)
        · have hleI : (i : Int) ≤ ((L - 1 : Nat) : Int) := by omega
          have hqEnn : (0 : Int) ≤ (qE.1 : Int) := Int.natCast_nonneg _
          nlinarith only [hd0, hleI, hlast, hqEnn]
      obtain ⟨hw, hsp, hmg⟩ := pos_seg_sound hs255 hL1 hbound hm hlll hgLo hqi hqnn hlast
      simp only [nat_div_eq, nat_mul_eq, nat_add_eq] at hsp hmg hw
      refine ⟨hw, hqEN.2, (hg L le_rfl).1, hqE_sum, ?_, hmg⟩
      simp only [Nat.cast_add, Nat.cast_mul]; rw [← hsp]; ring
    · have hc1f : (Nat.beq q1.2 0 && Nat.beq qE.2 0) = false := by
        by_cases h : q1.2 = 0
        · rw [h, show Nat.beq 0 0 = true from rfl, nat_beq_false' (fun he => hc1 ⟨h, he⟩)]; rfl
        · rw [nat_beq_false' h]; rfl
      rw [hc1f]; dsimp only []
      -- Case 2: both ≤ 0
      by_cases hc2 : q1.1 = 0 ∧ qE.1 = 0
      · rw [show (Nat.beq q1.1 0 && Nat.beq qE.1 0) = true by rw [hc2.1, hc2.2]; rfl]; dsimp only []
        have hlast : (qE.2 : Int) = (q1.2 : Int) + ((L - 1 : Nat) : Int) * ((runP : Int) - (runM : Int)) := by
          rw [hc2.1, hc2.2] at hqE_from_q1; dsimp [d] at hqE_from_q1
          have hneg : ((L - 1 : Nat) : Int) * ((runM : Int) - (runP : Int)) = -(((L - 1 : Nat) : Int) * ((runP : Int) - (runM : Int))) := by ring
          linarith only [hqE_from_q1, hneg]
        have hqi : ∀ i < L, -e4Q t (cur + i) = (q1.2 : Int) + (i : Int) * ((runP : Int) - (runM : Int)) := fun i hi => by
          rw [hq_i i hi, hc2.1]; dsimp [d]; ring
        have hqnp : ∀ i < L, e4Q t (cur + i) ≤ 0 := fun i hi => by
          have h1 := hqi i hi
          by_cases hd0 : 0 ≤ (runP : Int) - (runM : Int)
          · have h2 : (0 : Int) ≤ (q1.2 : Int) + (i : Int) * ((runP : Int) - (runM : Int)) :=
              add_nonneg (Int.natCast_nonneg _) (mul_nonneg (Int.natCast_nonneg _) hd0)
            linarith only [h1, h2]
          · have hleI : (i : Int) ≤ ((L - 1 : Nat) : Int) := by omega
            have hqEnn : (0 : Int) ≤ (qE.2 : Int) := Int.natCast_nonneg _
            nlinarith only [h1, hd0, hleI, hlast, hqEnn]
        obtain ⟨hw, hsm, hmg⟩ := neg_seg_sound hs255 hL1 hbound hm hlll hgHi hqi hqnp hlast
        simp only [nat_div_eq, nat_mul_eq, nat_add_eq] at hsm hmg hw
        refine ⟨hw, hqEN.2, (hg L le_rfl).1, hqE_sum, ?_, hmg⟩
        simp only [Nat.cast_add, Nat.cast_mul]; rw [← hsm]; ring
      · have hc2f : (Nat.beq q1.1 0 && Nat.beq qE.1 0) = false := by
          by_cases h : q1.1 = 0
          · rw [h, show Nat.beq 0 0 = true from rfl, nat_beq_false' (fun he => hc2 ⟨h, he⟩)]; rfl
          · rw [nat_beq_false' h]; rfl
        rw [hc2f]; dsimp only []
        -- Case 3: q1 > 0 and qEnd < 0
        by_cases hc3 : q1.2 = 0
        · rw [show Nat.beq q1.2 0 = true by rw [hc3]; rfl]; dsimp only []
          have hqE2_pos : 0 < qE.2 := Nat.pos_of_ne_zero (fun h => hc1 ⟨hc3, h⟩)
          have hqE1_0 : qE.1 = 0 := hqEN.2.resolve_right (by omega)
          have hq11_pos : 0 < q1.1 := Nat.pos_of_ne_zero (fun h => hc2 ⟨h, hqE1_0⟩)
          have hd_neg : d < 0 := by
            rw [hc3, hqE1_0] at hqE_from_q1
            simp only [Nat.cast_zero, sub_zero, zero_sub] at hqE_from_q1
            have hq1I : (0 : Int) < (q1.1 : Int) := Nat.cast_pos.mpr hq11_pos
            have hqEI : (0 : Int) < (qE.2 : Int) := Nat.cast_pos.mpr hqE2_pos
            have hLmI : (0 : Int) ≤ ((L - 1 : Nat) : Int) := Int.natCast_nonneg _
            nlinarith only [hqE_from_q1, hq1I, hqEI, hLmI]
          have hrunM0 : runM = 0 := hnormR.resolve_left (by dsimp [d] at hd_neg; omega)
          have hrunP_pos : 0 < runP := by dsimp [d] at hd_neg; omega
          have hd_eq : d = -(runP : Int) := by dsimp [d]; rw [hrunM0]; simp
          set L1 := q1.1 / runP + 1
          set pLast := q1.1 % runP
          set L2 := L - L1
          set nFirst := runP - pLast
          have hdiv_mod := Nat.div_add_mod q1.1 runP
          have hmod_lt : pLast < runP := Nat.mod_lt q1.1 hrunP_pos
          have hL1_lt : L1 < L := by
            rw [hc3, hqE1_0, hd_eq] at hqE_from_q1
            simp only [Nat.cast_zero, sub_zero, zero_sub, mul_neg] at hqE_from_q1
            have hqEI : (0 : Int) < (qE.2 : Int) := Nat.cast_pos.mpr hqE2_pos
            have hltI : (q1.1 : Int) < ((L - 1 : Nat) : Int) * (runP : Int) := by linarith only [hqE_from_q1, hqEI]
            have hlt : q1.1 < (L - 1) * runP := by exact_mod_cast hltI
            have : q1.1 / runP < L - 1 := (Nat.div_lt_iff_lt_mul hrunP_pos).mpr hlt
            omega
          have hL1_pos : 1 ≤ L1 := Nat.le_add_left 1 (q1.1 / runP)
          have hL2_pos : 1 ≤ L2 := by dsimp [L2]; omega
          have hlast1 : (pLast : Int) = (q1.1 : Int) + ((L1 - 1 : Nat) : Int) * ((0 : Int) - (runP : Int)) := by
            have h1 : (runP : Int) * ((q1.1 / runP : Nat) : Int) + (pLast : Int) = (q1.1 : Int) := by exact_mod_cast hdiv_mod
            rw [show L1 - 1 = q1.1 / runP by omega]; linarith
          have hqi1 : ∀ i < L1, e4Q t (cur + i) = (q1.1 : Int) + (i : Int) * ((0 : Int) - (runP : Int)) := fun i hi => by
            rw [hq_i i (by omega), hc3, hd_eq]; ring
          have hqnn1 : ∀ i < L1, 0 ≤ e4Q t (cur + i) := fun i hi => by
            rw [hqi1 i hi]; have hleI : (i : Int) ≤ ((L1 - 1 : Nat) : Int) := by omega
            have hpL : (0 : Int) ≤ (pLast : Int) := Int.natCast_nonneg _
            have hrP : (0 : Int) ≤ (runP : Int) := Int.natCast_nonneg _
            nlinarith only [hleI, hlast1, hpL, hrP]
          obtain ⟨hw1, hsp1, hmg1⟩ := pos_seg_sound hs255 hL1_pos (by omega) hm hlll hgLo hqi1 hqnn1 hlast1
          simp only [nat_div_eq, nat_mul_eq, nat_add_eq, Nat.mul_zero] at hw1 hsp1 hmg1
          set m1 := match Nat.beq a24 0 with | true => mgnL | false => addRampP mgnL cur L1 (a24 * q1.1) (a24 * pLast) 0 (a24 * runP)
          have hqi2 : ∀ i < L2, -e4Q t (cur + L1 + i) = (nFirst : Int) + (i : Int) * ((runP : Int) - (0 : Int)) := fun i hi => by
            rw [Nat.add_assoc, hq_i (L1 + i) (by omega), hc3, hd_eq]
            have hnf : (nFirst : Int) = (runP : Int) - (pLast : Int) := by dsimp [nFirst]; rw [Nat.cast_sub hmod_lt.le]
            have h1 : (runP : Int) * ((q1.1 / runP : Nat) : Int) + (pLast : Int) = (q1.1 : Int) := by exact_mod_cast hdiv_mod
            have hL1I : (L1 : Int) = ((q1.1 / runP : Nat) : Int) + 1 := Nat.cast_succ (q1.1 / runP)
            rw [hnf]; push_cast; rw [hL1I]; linarith
          have hqnp2 : ∀ i < L2, e4Q t (cur + L1 + i) ≤ 0 := fun i hi => by
            have h1 := hqi2 i hi
            have h2 : (0 : Int) ≤ (nFirst : Int) + (i : Int) * ((runP : Int) - (0 : Int)) := by
              rw [sub_zero]; exact add_nonneg (Int.natCast_nonneg _) (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
            linarith only [h1, h2]
          have hlast2 : (qE.2 : Int) = (nFirst : Int) + ((L2 - 1 : Nat) : Int) * ((runP : Int) - (0 : Int)) := by
            have h1 := hqi2 (L2 - 1) (by omega)
            have h2 := hq_i (L - 1) (by omega)
            rw [show cur + L1 + (L2 - 1) = cur + (L - 1) by omega] at h1
            rw [h2, ← hqE_from_q1, hqE1_0] at h1; simp at h1; linarith only [h1]
          obtain ⟨hw2, hsm2, hmg2⟩ := neg_seg_sound hs255 hL2_pos (by omega) hw1 hlll hgHi hqi2 hqnp2 hlast2
          simp only [nat_div_eq, nat_mul_eq, nat_add_eq, Nat.mul_zero] at hw2 hsm2 hmg2
          have hIco_sp : Finset.Ico cur (cur + L) = Finset.Ico cur (cur + L1) ∪ Finset.Ico (cur + L1) (cur + L1 + L2) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hIco_disj : Disjoint (Finset.Ico cur (cur + L1)) (Finset.Ico (cur + L1) (cur + L1 + L2)) :=
            Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_Ico] at h1 h2; omega
          set m2 := match Nat.beq b24 0 with | true => m1 | false => addRampM m1 (cur + L1) L2 (b24 * nFirst) (b24 * qE.2) (b24 * runP) 0
          refine ⟨hw2, hqEN.2, (hg L le_rfl).1, hqE_sum, ?_, ?_⟩
          · rw [hIco_sp, Finset.sum_union hIco_disj, ← hsp1, ← hsm2]; push_cast; ring
          · have hm_sp :
                ∑ k ∈ Finset.range (s - 1), ((mgnLVal m2 k - mgnLVal mgnL k : Int) : ℝ) * lllSlackR lllNat u k =
                (∑ k ∈ Finset.range (s - 1), ((mgnLVal m1 k - mgnLVal mgnL k : Int) : ℝ) * lllSlackR lllNat u k) +
                (∑ k ∈ Finset.range (s - 1), ((mgnLVal m2 k - mgnLVal m1 k : Int) : ℝ) * lllSlackR lllNat u k) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
            have hrhs : g * (∑ k ∈ Finset.Ico cur (cur + L), (e4Q t k : ℝ) * lllSlackR lllNat u k) =
                g * (∑ k ∈ Finset.Ico cur (cur + L1), (e4Q t k : ℝ) * lllSlackR lllNat u k) +
                g * (∑ k ∈ Finset.Ico (cur + L1) (cur + L1 + L2), (e4Q t k : ℝ) * lllSlackR lllNat u k) := by
              rw [hIco_sp, Finset.sum_union hIco_disj, mul_add]
            linarith only [hm_sp, hrhs, hmg1, hmg2]
        -- Case 4: q1 < 0 and qEnd > 0
        · rw [nat_beq_false' hc3]; dsimp only []
          have hq12_pos : 0 < q1.2 := Nat.pos_of_ne_zero hc3
          have hq11_0 : q1.1 = 0 := hq1N.2.resolve_right hc3
          have hqE1_pos : 0 < qE.1 := Nat.pos_of_ne_zero (fun h => hc2 ⟨hq11_0, h⟩)
          have hqE2_0 : qE.2 = 0 := hqEN.2.resolve_left (by omega)
          have hd_pos : 0 < d := by
            rw [hq11_0, hqE2_0] at hqE_from_q1
            simp only [Nat.cast_zero, sub_zero, zero_sub] at hqE_from_q1
            have hq1I : (0 : Int) < (q1.2 : Int) := Nat.cast_pos.mpr hq12_pos
            have hqEI : (0 : Int) < (qE.1 : Int) := Nat.cast_pos.mpr hqE1_pos
            have hLmI : (0 : Int) ≤ ((L - 1 : Nat) : Int) := Int.natCast_nonneg _
            nlinarith only [hqE_from_q1, hq1I, hqEI, hLmI]
          have hrunP0 : runP = 0 := hnormR.resolve_right (by dsimp [d] at hd_pos; omega)
          have hrunM_pos : 0 < runM := by dsimp [d] at hd_pos; omega
          have hd_eq : d = (runM : Int) := by dsimp [d]; rw [hrunP0]; simp
          set L1 := q1.2 / runM + 1
          set nLast := q1.2 % runM
          set L2 := L - L1
          set pFirst := runM - nLast
          have hdiv_mod := Nat.div_add_mod q1.2 runM
          have hmod_lt : nLast < runM := Nat.mod_lt q1.2 hrunM_pos
          have hL1_lt : L1 < L := by
            rw [hq11_0, hqE2_0, hd_eq] at hqE_from_q1
            simp only [Nat.cast_zero, sub_zero, zero_sub] at hqE_from_q1
            have hqEI : (0 : Int) < (qE.1 : Int) := Nat.cast_pos.mpr hqE1_pos
            have hltI : (q1.2 : Int) < ((L - 1 : Nat) : Int) * (runM : Int) := by linarith only [hqE_from_q1, hqEI]
            have hlt : q1.2 < (L - 1) * runM := by exact_mod_cast hltI
            have : q1.2 / runM < L - 1 := (Nat.div_lt_iff_lt_mul hrunM_pos).mpr hlt
            omega
          have hL1_pos : 1 ≤ L1 := Nat.le_add_left 1 (q1.2 / runM)
          have hL2_pos : 1 ≤ L2 := by dsimp [L2]; omega
          have hlast1 : (nLast : Int) = (q1.2 : Int) + ((L1 - 1 : Nat) : Int) * ((0 : Int) - (runM : Int)) := by
            have h1 : (runM : Int) * ((q1.2 / runM : Nat) : Int) + (nLast : Int) = (q1.2 : Int) := by exact_mod_cast hdiv_mod
            rw [show L1 - 1 = q1.2 / runM by omega]; linarith
          have hqi1 : ∀ i < L1, -e4Q t (cur + i) = (q1.2 : Int) + (i : Int) * ((0 : Int) - (runM : Int)) := fun i hi => by
            rw [hq_i i (by omega), hq11_0, hd_eq]; ring
          have hqnp1 : ∀ i < L1, e4Q t (cur + i) ≤ 0 := fun i hi => by
            have h1 := hqi1 i hi; have hleI : (i : Int) ≤ ((L1 - 1 : Nat) : Int) := by omega
            have hnL : (0 : Int) ≤ (nLast : Int) := Int.natCast_nonneg _
            have hrM : (0 : Int) ≤ (runM : Int) := Int.natCast_nonneg _
            nlinarith only [h1, hleI, hlast1, hnL, hrM]
          obtain ⟨hw1, hsm1, hmg1⟩ := neg_seg_sound hs255 hL1_pos (by omega) hm hlll hgHi hqi1 hqnp1 hlast1
          simp only [nat_div_eq, nat_mul_eq, nat_add_eq, Nat.mul_zero] at hw1 hsm1 hmg1
          set m1 := match Nat.beq b24 0 with | true => mgnL | false => addRampM mgnL cur L1 (b24 * q1.2) (b24 * nLast) 0 (b24 * runM)
          have hqi2 : ∀ i < L2, e4Q t (cur + L1 + i) = (pFirst : Int) + (i : Int) * ((runM : Int) - (0 : Int)) := fun i hi => by
            rw [Nat.add_assoc, hq_i (L1 + i) (by omega), hq11_0, hd_eq]
            have hpf : (pFirst : Int) = (runM : Int) - (nLast : Int) := by dsimp [pFirst]; rw [Nat.cast_sub hmod_lt.le]
            have h1 : (runM : Int) * ((q1.2 / runM : Nat) : Int) + (nLast : Int) = (q1.2 : Int) := by exact_mod_cast hdiv_mod
            have hL1I : (L1 : Int) = ((q1.2 / runM : Nat) : Int) + 1 := Nat.cast_succ (q1.2 / runM)
            rw [hpf]; push_cast; rw [hL1I]; linarith
          have hqnn2 : ∀ i < L2, 0 ≤ e4Q t (cur + L1 + i) := fun i hi => by
            rw [hqi2 i hi, sub_zero]; exact add_nonneg (Int.natCast_nonneg _) (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
          have hlast2 : (qE.1 : Int) = (pFirst : Int) + ((L2 - 1 : Nat) : Int) * ((runM : Int) - (0 : Int)) := by
            have h1 := hqi2 (L2 - 1) (by omega)
            have h2 := hq_i (L - 1) (by omega)
            rw [show cur + L1 + (L2 - 1) = cur + (L - 1) by omega] at h1
            rw [h2, ← hqE_from_q1, hqE2_0] at h1; simp at h1; linarith only [h1]
          obtain ⟨hw2, hsp2, hmg2⟩ := pos_seg_sound hs255 hL2_pos (by omega) hw1 hlll hgLo hqi2 hqnn2 hlast2
          simp only [nat_div_eq, nat_mul_eq, nat_add_eq, Nat.mul_zero] at hw2 hsp2 hmg2
          have hIco_sp : Finset.Ico cur (cur + L) = Finset.Ico cur (cur + L1) ∪ Finset.Ico (cur + L1) (cur + L1 + L2) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hIco_disj : Disjoint (Finset.Ico cur (cur + L1)) (Finset.Ico (cur + L1) (cur + L1 + L2)) :=
            Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_Ico] at h1 h2; omega
          set m2 := match Nat.beq a24 0 with | true => m1 | false => addRampP m1 (cur + L1) L2 (a24 * pFirst) (a24 * qE.1) (a24 * runM) 0
          refine ⟨hw2, hqEN.2, (hg L le_rfl).1, hqE_sum, ?_, ?_⟩
          · rw [hIco_sp, Finset.sum_union hIco_disj, ← hsm1, ← hsp2]; push_cast; ring
          · have hm_sp :
                ∑ k ∈ Finset.range (s - 1), ((mgnLVal m2 k - mgnLVal mgnL k : Int) : ℝ) * lllSlackR lllNat u k =
                (∑ k ∈ Finset.range (s - 1), ((mgnLVal m1 k - mgnLVal mgnL k : Int) : ℝ) * lllSlackR lllNat u k) +
                (∑ k ∈ Finset.range (s - 1), ((mgnLVal m2 k - mgnLVal m1 k : Int) : ℝ) * lllSlackR lllNat u k) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
            have hrhs : g * (∑ k ∈ Finset.Ico cur (cur + L), (e4Q t k : ℝ) * lllSlackR lllNat u k) =
                g * (∑ k ∈ Finset.Ico cur (cur + L1), (e4Q t k : ℝ) * lllSlackR lllNat u k) +
                g * (∑ k ∈ Finset.Ico (cur + L1) (cur + L1 + L2), (e4Q t k : ℝ) * lllSlackR lllNat u k) := by
              rw [hIco_sp, Finset.sum_union hIco_disj, mul_add]
            linarith only [hm_sp, hrhs, hmg1, hmg2]

private def SweepADRInv (s lllNat : Nat) (g : ℝ) (t m0 : E4Tree) (u : Nat → ℝ)
    (dotP0 dotM0 bound : Nat) : Option ADRState → Prop
  | none => True
  | some st =>
      st.mgnL.WF 4 ∧
      st.cur ≤ min bound s ∧
      (st.runP = 0 ∨ st.runM = 0) ∧
      (st.qP = 0 ∨ st.qM = 0) ∧
      (st.cur < s → (st.runP : Int) - (st.runM : Int) = ∑ r ∈ Finset.range st.cur, e4Df t r) ∧
      (st.cur < s → (st.qP : Int) - (st.qM : Int) = ∑ j ∈ Finset.range st.cur, (-e4Coeff t j)) ∧
      (st.cur = s → ∑ j ∈ Finset.range s, (-e4Coeff t j) = 0) ∧
      (∀ k, st.cur ≤ k → k < min bound s → e4Pt t k = 0 ∧ e4Df t k = 0) ∧
      ((st.dotP : Int) - (st.dotM : Int)) - ((dotP0 : Int) - (dotM0 : Int)) =
        (∑ k ∈ Finset.range (min st.cur (s - 1)), e4Q t k) * (lllNat : Int) ∧
      (∑ k ∈ Finset.range (s - 1), ((mgnLVal st.mgnL k - mgnLVal m0 k : Int) : ℝ) * lllSlackR lllNat u k) / 16777216 ≤
        g * (∑ k ∈ Finset.range (min st.cur (s - 1)), (e4Q t k : ℝ) * lllSlackR lllNat u k)

private lemma stepADR_sound {s lllNat a24 b24 k pP pM dP dM dotP0 dotM0 : Nat}
    {t m0 : E4Tree} {u : Nat → ℝ} {g : ℝ}
    (hs1 : 1 ≤ s) (hs255 : s ≤ 255)
    (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216)
    (hgLo : (a24 : ℝ) ≤ 16777216 * g) (hgHi : 16777216 * g ≤ (b24 : ℝ))
    (heq : e4Sem 4 t k = ((pP : Int) - (pM : Int), (dP : Int) - (dM : Int)))
    {stOpt : Option ADRState} (hinv : SweepADRInv s lllNat g t m0 u dotP0 dotM0 k stOpt) :
    SweepADRInv s lllNat g t m0 u dotP0 dotM0 (k + 1) (stepADR (s - 1) lllNat a24 b24 k pP pM dP dM stOpt) := by
  cases stOpt with
  | none => trivial
  | some st =>
    rcases hinv with ⟨hwm, hcur, hnormR, hnormQ, hrun, hq, hdone, hzero, hdot, hmgn⟩
    unfold stepADR; dsimp only []
    by_cases hlt : s - 1 < k
    · rw [nat_blt_true' hlt]; dsimp only [SweepADRInv]
      rw [show min (k + 1) s = min k s by omega]
      exact ⟨hwm, hcur, hnormR, hnormQ, hrun, hq, hdone, hzero, hdot, hmgn⟩
    · rw [nat_blt_false' hlt]; dsimp only []
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
      have hks : k < s := by omega
      have hcur_le : st.cur ≤ k := by omega
      set L := k - st.cur
      have hcurL : st.cur + L = k := by omega
      have hgap := jumpSignedGap_sound (s := s) (lllNat := lllNat) (a24 := a24) (b24 := b24)
        (cur := st.cur) (L := L) (runP := st.runP) (runM := st.runM) (qP := st.qP) (qM := st.qM)
        (dotP := st.dotP) (dotM := st.dotM) (t := t) (mgnL := st.mgnL) (u := u) (g := g)
        hs255 (by omega) hwm hnormR hnormQ hlll hgLo hgHi (hrun (by omega)) (hq (by omega))
        (fun x hx1 hx2 => hzero x hx1 (by omega))
      set gres := jumpSignedGap lllNat a24 b24 st.cur L st.runP st.runM st.qP st.qM st.dotP st.dotM st.mgnL
      rcases gres with ⟨qBP, qBM, dotP1, dotM1, mgnL1⟩
      rcases hgap with ⟨hwm1, hnormB, hrun_k, hq_k, hdot_gap, hmgn_gap⟩
      rw [hcurL] at hrun_k hq_k hdot_gap hmgn_gap
      have hsp_k : Finset.range k = Finset.range st.cur ∪ Finset.Ico st.cur k := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj_k : Disjoint (Finset.range st.cur) (Finset.Ico st.cur k) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have hminC : min st.cur (s - 1) = st.cur := by omega
      rw [hminC] at hdot hmgn
      have hdot_k : ((dotP1 : Int) - (dotM1 : Int)) - ((dotP0 : Int) - (dotM0 : Int)) =
          (∑ j ∈ Finset.range k, e4Q t j) * (lllNat : Int) := by
        rw [hsp_k, Finset.sum_union hdisj_k, add_mul]; linarith only [hdot, hdot_gap]
      have hmgn_k : (∑ j ∈ Finset.range (s - 1), ((mgnLVal mgnL1 j - mgnLVal m0 j : Int) : ℝ) * lllSlackR lllNat u j) / 16777216 ≤
          g * (∑ j ∈ Finset.range k, (e4Q t j : ℝ) * lllSlackR lllNat u j) := by
        have hm_sp :
            ∑ j ∈ Finset.range (s - 1), ((mgnLVal mgnL1 j - mgnLVal m0 j : Int) : ℝ) * lllSlackR lllNat u j =
            (∑ j ∈ Finset.range (s - 1), ((mgnLVal st.mgnL j - mgnLVal m0 j : Int) : ℝ) * lllSlackR lllNat u j) +
            (∑ j ∈ Finset.range (s - 1), ((mgnLVal mgnL1 j - mgnLVal st.mgnL j : Int) : ℝ) * lllSlackR lllNat u j) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring
        have hrhs : g * (∑ j ∈ Finset.range k, (e4Q t j : ℝ) * lllSlackR lllNat u j) =
            g * (∑ j ∈ Finset.range st.cur, (e4Q t j : ℝ) * lllSlackR lllNat u j) +
            g * (∑ j ∈ Finset.Ico st.cur k, (e4Q t j : ℝ) * lllSlackR lllNat u j) := by
          rw [hsp_k, Finset.sum_union hdisj_k, mul_add]
        linarith only [hm_sp, hrhs, hmgn, hmgn_gap]
      have hrN := norm_pair_eq (st.runP + dP) (st.runM + dM)
      simp only [nat_add_eq, nat_sub_eq] at hrN
      set rN := match Nat.ble (st.runM + dM) (st.runP + dP) with
        | true => (st.runP + dP - (st.runM + dM), 0) | false => (0, st.runM + dM - (st.runP + dP))
      have hrun_next : (rN.1 : Int) - (rN.2 : Int) = ∑ r ∈ Finset.range (k + 1), e4Df t r := by
        rw [Finset.sum_range_succ, hrun_k]
        have hd_eq : e4Df t k = (dP : Int) - (dM : Int) := by unfold e4Df; rw [heq]
        have h1 := hrN.1; dsimp [rN] at h1 ⊢; rw [h1, hd_eq]; push_cast; ring
      have hqAtN := norm_pair_eq (qBP + pM + rN.2) (qBM + pP + rN.1)
      simp only [nat_add_eq, nat_sub_eq] at hqAtN
      set qAt := match Nat.ble (qBM + pP + rN.1) (qBP + pM + rN.2) with
        | true => (qBP + pM + rN.2 - (qBM + pP + rN.1), 0)
        | false => (0, qBM + pP + rN.1 - (qBP + pM + rN.2))
      have hpt_eq : e4Pt t k = (pP : Int) - (pM : Int) := by unfold e4Pt; rw [heq]
      have hq_next : (qAt.1 : Int) - (qAt.2 : Int) = ∑ j ∈ Finset.range (k + 1), (-e4Coeff t j) := by
        rw [Finset.sum_range_succ, ← hq_k]; unfold e4Coeff; rw [hpt_eq, ← hrun_next]
        have h1 := hqAtN.1; dsimp [qAt] at h1 ⊢; rw [h1]; push_cast; ring
      by_cases hklast : k = s - 1
      · rw [show Nat.beq k (s - 1) = true by rw [hklast]; exact Nat.beq_refl _]; dsimp only []
        cases hbq : Nat.beq qAt.1 qAt.2
        · trivial
        · dsimp only [SweepADRInv]
          have heq0 : qAt.1 = qAt.2 := Nat.eq_of_beq_eq_true hbq
          have hk1s : k + 1 = s := by omega
          refine ⟨hwm1, by omega, Or.inl rfl, Or.inl rfl, fun h => by omega, fun h => by omega,
            fun _ => by rw [← hk1s, ← hq_next, heq0]; simp, fun _ _ _ => by omega, ?_, ?_⟩
          · rw [show min (s - 1 + 1) (s - 1) = k by omega]; exact hdot_k
          · rw [show min (s - 1 + 1) (s - 1) = k by omega]; exact hmgn_k
      · rw [nat_beq_false' hklast]; dsimp only []
        have hks1 : k < s - 1 := by omega
        have hmin1 : min (k + 1) (s - 1) = k + 1 := by omega
        have hsk_nn : 0 ≤ lllSlackR lllNat u k := by unfold lllSlackR; linarith [hlll k hks1]
        by_cases hqm0 : qAt.2 = 0
        · rw [show Nat.beq qAt.2 0 = true by rw [hqm0]; rfl]; dsimp only []
          have hqek : e4Q t k = (qAt.1 : Int) := by unfold e4Q; rw [← hq_next, hqm0]; simp
          set m2 := match Nat.beq a24 0 || Nat.beq qAt.1 0 with
            | true => mgnL1 | false => e4Add4 (e4Add4 mgnL1 k (a24 * qAt.1) 0 0 0) (k + 1) 0 (a24 * qAt.1) 0 0
          have hm2_spec : m2.WF 4 ∧ ∀ j < s - 1, mgnLVal m2 j - mgnLVal mgnL1 j = if j = k then ((a24 * qAt.1 : Nat) : Int) else 0 := by
            dsimp only [m2]
            by_cases hskip : a24 = 0 ∨ qAt.1 = 0
            · have hb : (Nat.beq a24 0 || Nat.beq qAt.1 0) = true := by rcases hskip with h | h <;> simp [h]
              rw [hb]; refine ⟨hwm1, fun j _ => ?_⟩; rcases hskip with h | h <;> simp [h]
            · push_neg at hskip
              rw [nat_beq_false' hskip.1, nat_beq_false' hskip.2]; simp only [Bool.or_self]
              obtain ⟨hwA, hvA⟩ := mgnLVal_add4 hwm1 (idx := k) (by omega) (a24 * qAt.1) 0 0 0
              obtain ⟨hwB, hvB⟩ := mgnLVal_add4 hwA (idx := k + 1) (by omega) 0 (a24 * qAt.1) 0 0
              refine ⟨hwB, fun j hj => ?_⟩
              rw [hvB j (by omega), hvA j (by omega)]
              by_cases hjk : j = k
              · subst j; simp [show ¬(k + 1 ≤ k) by omega]
              · by_cases hltj : k ≤ j
                · simp [hjk, hltj, show k + 1 ≤ j by omega]
                · simp [hjk, hltj, show ¬(k + 1 ≤ j) by omega]
          dsimp only [SweepADRInv]
          refine ⟨hm2_spec.1, by omega, hrN.2, Or.inr rfl, fun _ => hrun_next, fun _ => by simpa [hqm0] using hq_next,
            fun h => by omega, fun _ _ _ => by omega, ?_, ?_⟩
          · rw [hmin1, Finset.sum_range_succ, add_mul, hqek]; simp only [Nat.cast_add, Nat.cast_mul]; linarith only [hdot_k]
          · rw [hmin1, Finset.sum_range_succ, mul_add]
            have hdiff : ∑ j ∈ Finset.range (s - 1), ((mgnLVal m2 j - mgnLVal m0 j : Int) : ℝ) * lllSlackR lllNat u j =
                (∑ j ∈ Finset.range (s - 1), ((mgnLVal mgnL1 j - mgnLVal m0 j : Int) : ℝ) * lllSlackR lllNat u j) +
                ((a24 * qAt.1 : Nat) : ℝ) * lllSlackR lllNat u k := by
              have hpt : ∀ j ∈ Finset.range (s - 1),
                  ((mgnLVal m2 j - mgnLVal m0 j : Int) : ℝ) * lllSlackR lllNat u j =
                  ((mgnLVal mgnL1 j - mgnLVal m0 j : Int) : ℝ) * lllSlackR lllNat u j +
                  (if j = k then ((a24 * qAt.1 : Nat) : ℝ) * lllSlackR lllNat u j else 0) := fun j hj => by
                have := hm2_spec.2 j (Finset.mem_range.mp hj)
                split_ifs with h
                · rw [if_pos h] at this
                  have hI : mgnLVal m2 j - mgnLVal m0 j = (mgnLVal mgnL1 j - mgnLVal m0 j) + ((a24 * qAt.1 : Nat) : Int) := by omega
                  have hR : ((mgnLVal m2 j - mgnLVal m0 j : Int) : ℝ) =
                      ((mgnLVal mgnL1 j - mgnLVal m0 j : Int) : ℝ) + ((a24 * qAt.1 : Nat) : ℝ) := by exact_mod_cast hI
                  rw [hR, add_mul]
                · rw [ite_eq_right h] at this
                  have : mgnLVal m2 j = mgnLVal mgnL1 j := by omega
                  rw [this]; ring
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
              congr 1; rw [Finset.sum_eq_single k] <;> [simp; (intro j _ hne; simp [hne]); (intro hnot; exact absurd (Finset.mem_range.mpr hks1) hnot)]
            rw [hdiff, hqek, add_div]
            have hstep := mul_le_mul_of_nonneg_right hgLo (mul_nonneg (Nat.cast_nonneg qAt.1) hsk_nn)
            have hstep' : ((a24 * qAt.1 : Nat) : ℝ) * lllSlackR lllNat u k / 16777216 ≤ g * (((qAt.1 : Int) : ℝ) * lllSlackR lllNat u k) := by
              push_cast
              linarith only [hstep,
                show (a24 : ℝ) * ((qAt.1 : ℝ) * lllSlackR lllNat u k) = (a24 : ℝ) * (qAt.1 : ℝ) * lllSlackR lllNat u k by ring,
                show 16777216 * g * ((qAt.1 : ℝ) * lllSlackR lllNat u k) = 16777216 * (g * ((qAt.1 : ℝ) * lllSlackR lllNat u k)) by ring]
            linarith only [hmgn_k, hstep']
        · rw [nat_beq_false' hqm0]; dsimp only []
          have hqp0 : qAt.1 = 0 := hqAtN.2.resolve_right hqm0
          have hqek : e4Q t k = -(qAt.2 : Int) := by unfold e4Q; rw [← hq_next, hqp0]; simp
          set m2 := match Nat.beq b24 0 with
            | true => mgnL1 | false => e4Add4 (e4Add4 mgnL1 k 0 (b24 * qAt.2) 0 0) (k + 1) (b24 * qAt.2) 0 0 0
          have hm2_spec : m2.WF 4 ∧ ∀ j < s - 1, mgnLVal m2 j - mgnLVal mgnL1 j = if j = k then -((b24 * qAt.2 : Nat) : Int) else 0 := by
            dsimp only [m2]
            by_cases hb0 : b24 = 0
            · rw [hb0]; simp [hwm1]
            · rw [nat_beq_false' hb0]
              obtain ⟨hwA, hvA⟩ := mgnLVal_add4 hwm1 (idx := k) (by omega) 0 (b24 * qAt.2) 0 0
              obtain ⟨hwB, hvB⟩ := mgnLVal_add4 hwA (idx := k + 1) (by omega) (b24 * qAt.2) 0 0 0
              refine ⟨hwB, fun j hj => ?_⟩
              rw [hvB j (by omega), hvA j (by omega)]
              by_cases hjk : j = k
              · subst j; simp [show ¬(k + 1 ≤ k) by omega]
              · by_cases hltj : k ≤ j
                · simp [hjk, hltj, show k + 1 ≤ j by omega]
                · simp [hjk, hltj, show ¬(k + 1 ≤ j) by omega]
          dsimp only [SweepADRInv]
          refine ⟨hm2_spec.1, by omega, hrN.2, Or.inl rfl, fun _ => hrun_next, fun _ => by simpa [hqp0] using hq_next,
            fun h => by omega, fun _ _ _ => by omega, ?_, ?_⟩
          · rw [hmin1, Finset.sum_range_succ, add_mul, hqek]; simp only [Nat.cast_add, Nat.cast_mul]; linarith only [hdot_k]
          · rw [hmin1, Finset.sum_range_succ, mul_add]
            have hdiff : ∑ j ∈ Finset.range (s - 1), ((mgnLVal m2 j - mgnLVal m0 j : Int) : ℝ) * lllSlackR lllNat u j =
                (∑ j ∈ Finset.range (s - 1), ((mgnLVal mgnL1 j - mgnLVal m0 j : Int) : ℝ) * lllSlackR lllNat u j) -
                ((b24 * qAt.2 : Nat) : ℝ) * lllSlackR lllNat u k := by
              have hpt : ∀ j ∈ Finset.range (s - 1),
                  ((mgnLVal m2 j - mgnLVal m0 j : Int) : ℝ) * lllSlackR lllNat u j =
                  ((mgnLVal mgnL1 j - mgnLVal m0 j : Int) : ℝ) * lllSlackR lllNat u j -
                  (if j = k then ((b24 * qAt.2 : Nat) : ℝ) * lllSlackR lllNat u j else 0) := fun j hj => by
                have := hm2_spec.2 j (Finset.mem_range.mp hj)
                split_ifs with h
                · rw [if_pos h] at this
                  have hI : mgnLVal m2 j - mgnLVal m0 j = (mgnLVal mgnL1 j - mgnLVal m0 j) - ((b24 * qAt.2 : Nat) : Int) := by omega
                  have hR : ((mgnLVal m2 j - mgnLVal m0 j : Int) : ℝ) =
                      ((mgnLVal mgnL1 j - mgnLVal m0 j : Int) : ℝ) - ((b24 * qAt.2 : Nat) : ℝ) := by exact_mod_cast hI
                  rw [hR, sub_mul]
                · rw [ite_eq_right h] at this
                  have : mgnLVal m2 j = mgnLVal mgnL1 j := by omega
                  rw [this]; ring
              rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
              congr 1; rw [Finset.sum_eq_single k] <;> [simp; (intro j _ hne; simp [hne]); (intro hnot; exact absurd (Finset.mem_range.mpr hks1) hnot)]
            rw [hdiff, hqek, sub_div, Int.cast_neg]
            have hstep := mul_le_mul_of_nonneg_right hgHi (mul_nonneg (Nat.cast_nonneg qAt.2) hsk_nn)
            have hstep' : -(((b24 * qAt.2 : Nat) : ℝ) * lllSlackR lllNat u k / 16777216) ≤ g * (-((qAt.2 : Int) : ℝ) * lllSlackR lllNat u k) := by
              push_cast
              linarith only [hstep,
                show (b24 : ℝ) * ((qAt.2 : ℝ) * lllSlackR lllNat u k) = (b24 : ℝ) * (qAt.2 : ℝ) * lllSlackR lllNat u k by ring,
                show 16777216 * g * ((qAt.2 : ℝ) * lllSlackR lllNat u k) = -16777216 * (g * (-(qAt.2 : ℝ) * lllSlackR lllNat u k)) by ring]
            linarith only [hmgn_k, hstep']

private lemma wA_step_sound {s lllNat a24 b24 d dotP0 dotM0 : Nat} {tRoot m0 : E4Tree} {u : Nat → ℝ} {g : ℝ}
    {w : Nat → Nat → Nat → Nat → Nat → E4Tree → Option ADRState → Option ADRState}
    (hw : ∀ base sub st, sub.WF d → base + 4 ^ d ≤ 256 →
      (∀ j < 4 ^ d, e4Sem d sub j = e4Sem 4 tRoot (base + j)) →
      SweepADRInv s lllNat g tRoot m0 u dotP0 dotM0 base st →
      SweepADRInv s lllNat g tRoot m0 u dotP0 dotM0 (base + 4 ^ d) (w (s - 1) lllNat a24 b24 base sub st))
    (base : Nat) (sub : E4Tree) (st : Option ADRState) :
    sub.WF (d + 1) → base + 4 * 4 ^ d ≤ 256 →
    (∀ j < 4 * 4 ^ d, e4Sem (d + 1) sub j = e4Sem 4 tRoot (base + j)) →
    SweepADRInv s lllNat g tRoot m0 u dotP0 dotM0 base st →
    let B := 4 ^ d
    SweepADRInv s lllNat g tRoot m0 u dotP0 dotM0 (base + 4 * B)
      (match sub with
       | .node c0 c1 c2 c3 =>
           match Nat.blt (s - 1) base with
           | true => st
           | false => w (s - 1) lllNat a24 b24 (Nat.add base (3 * B)) c3
               (w (s - 1) lllNat a24 b24 (Nat.add base (2 * B)) c2
                 (w (s - 1) lllNat a24 b24 (Nat.add base B) c1 (w (s - 1) lllNat a24 b24 base c0 st)))
       | _ => st) := by
  intro hsub hbase heq hinv
  dsimp only []; set B := 4 ^ d
  cases sub with
  | leaf _ _ _ _ => exact hsub.elim
  | zero =>
    cases st with
    | none => trivial
    | some st0 =>
      rcases hinv with ⟨hwm, hcur, hnormR, hnormQ, hrun, hq, hdone, hzero, hdot, hmgn⟩
      refine ⟨hwm, by omega, hnormR, hnormQ, hrun, hq, hdone, fun k hk1 hk2 => ?_, hdot, hmgn⟩
      by_cases hkb : k < base
      · exact hzero k hk1 (by omega)
      · have h1 := (heq (k - base) (by omega)).symm
        rw [show base + (k - base) = k by omega, e4Sem_zero] at h1
        exact ⟨by unfold e4Pt; rw [h1], by unfold e4Df; rw [h1]⟩
  | node c0 c1 c2 c3 =>
    rcases hsub with ⟨hw0, hw1, hw2, hw3⟩
    by_cases hcut : s - 1 < base
    · rw [nat_blt_true' hcut]
      cases st with
      | none => trivial
      | some st0 =>
        rcases hinv with ⟨hwm, hcur, hnormR, hnormQ, hrun, hq, hdone, hzero, hdot, hmgn⟩
        exact ⟨hwm, by omega, hnormR, hnormQ, hrun, hq, hdone, fun k hk1 hk2 => hzero k hk1 (by omega), hdot, hmgn⟩
    · rw [nat_blt_false' hcut]
      have hB : 4 ^ d = B := rfl
      have h0 : ∀ j < B, e4Sem d c0 j = e4Sem 4 tRoot (base + j) := fun j hj => by
        have := heq j (by omega); simp only [e4Sem, hB, hj, show j < 2 * B by omega, ↓reduceIte] at this; exact this
      have h1 : ∀ j < B, e4Sem d c1 j = e4Sem 4 tRoot (base + B + j) := fun j hj => by
        have := heq (B + j) (by omega); simp only [e4Sem, hB, show B + j < 2 * B by omega, show ¬(B + j < B) by omega, ↓reduceIte, Nat.add_sub_cancel_left] at this
        simpa [Nat.add_assoc] using this
      have h2 : ∀ j < B, e4Sem d c2 j = e4Sem 4 tRoot (base + 2 * B + j) := fun j hj => by
        have := heq (2 * B + j) (by omega); simp only [e4Sem, hB, show ¬(2 * B + j < 2 * B) by omega, show 2 * B + j < 3 * B by omega, ↓reduceIte, Nat.add_sub_cancel_left] at this
        simpa [Nat.add_assoc] using this
      have h3 : ∀ j < B, e4Sem d c3 j = e4Sem 4 tRoot (base + 3 * B + j) := fun j hj => by
        have := heq (3 * B + j) (by omega); simp only [e4Sem, hB, show ¬(3 * B + j < 2 * B) by omega, show ¬(3 * B + j < 3 * B) by omega, ↓reduceIte, Nat.add_sub_cancel_left] at this
        simpa [Nat.add_assoc] using this
      have s0 := hw base c0 st hw0 (by omega) h0 hinv
      have s1 := hw (base + B) c1 _ hw1 (by omega) h1 s0
      have s2 := hw (base + 2 * B) c2 _ hw2 (by omega) h2 (by simpa [Nat.add_assoc, show B + B = 2 * B by omega] using s1)
      have s3 := hw (base + 3 * B) c3 _ hw3 (by omega) h3 (by simpa [Nat.add_assoc, show 2 * B + B = 3 * B by omega] using s2)
      simpa [nat_add_eq, Nat.add_assoc, show 3 * B + B = 4 * B by omega] using s3

private lemma sweepE4ADR_sound {s lllNat a24 b24 dotP0 dotM0 dotPF dotMF : Nat}
    {t m0 mF : E4Tree} {u : Nat → ℝ} {g : ℝ}
    (hs1 : 1 ≤ s) (hs255 : s ≤ 255) (ht : t.WF 4) (hm0 : m0.WF 4)
    (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216)
    (hgLo : (a24 : ℝ) ≤ 16777216 * g) (hgHi : 16777216 * g ≤ (b24 : ℝ))
    (hchk : sweepE4ADR s lllNat a24 b24 t dotP0 dotM0 m0 = some (dotPF, dotMF, mF)) :
    mF.WF 4 ∧
    ∃ slk : ℝ,
      -(e4LinVal s t u) = (((dotPF : ℝ) - (dotMF : ℝ)) - ((dotP0 : ℝ) - (dotM0 : ℝ))) / 16777216 - slk ∧
      (∑ k ∈ Finset.range (s - 1), ((mgnLVal mF k - mgnLVal m0 k : Int) : ℝ) * lllSlackR lllNat u k) / 16777216 ≤ g * slk := by
  have hw0 : ∀ base sub st, sub.WF 0 → base + 1 ≤ 256 →
      (∀ j < 1, e4Sem 0 sub j = e4Sem 4 t (base + j)) →
      SweepADRInv s lllNat g t m0 u dotP0 dotM0 base st →
      SweepADRInv s lllNat g t m0 u dotP0 dotM0 (base + 1) (wA0 (s - 1) lllNat a24 b24 base sub st) := by
    intro base sub st hwf hb heq hinv
    cases sub with
    | node _ _ _ _ => exact hwf.elim
    | zero =>
      cases st with
      | none => trivial
      | some st0 =>
        rcases hinv with ⟨hwm, hcur, hnormR, hnormQ, hrun, hq, hdone, hzero, hdot, hmgn⟩
        refine ⟨hwm, by omega, hnormR, hnormQ, hrun, hq, hdone, fun k hk1 hk2 => ?_, hdot, hmgn⟩
        by_cases hkb : k < base
        · exact hzero k hk1 (by omega)
        · have hke : k = base := by omega
          subst hke; have h1 := (heq 0 (by decide)).symm; simp [e4Sem] at h1
          exact ⟨by unfold e4Pt; rw [h1], by unfold e4Df; rw [h1]⟩
    | leaf pP pM dP dM =>
      have h1 := (heq 0 (by decide)).symm; simp [e4Sem] at h1
      exact stepADR_sound hs1 hs255 hlll hgLo hgHi h1 hinv
  have hw1 : ∀ base sub st, sub.WF 1 → base + 4 ≤ 256 → (∀ j < 4, e4Sem 1 sub j = e4Sem 4 t (base + j)) →
      SweepADRInv s lllNat g t m0 u dotP0 dotM0 base st →
      SweepADRInv s lllNat g t m0 u dotP0 dotM0 (base + 4) (wA1 (s - 1) lllNat a24 b24 base sub st) :=
    fun base sub st hwf hb heq hinv => by simpa [wA1] using wA_step_sound (d := 0) (w := wA0) hw0 base sub st hwf hb heq hinv
  have hw2 : ∀ base sub st, sub.WF 2 → base + 16 ≤ 256 → (∀ j < 16, e4Sem 2 sub j = e4Sem 4 t (base + j)) →
      SweepADRInv s lllNat g t m0 u dotP0 dotM0 base st →
      SweepADRInv s lllNat g t m0 u dotP0 dotM0 (base + 16) (wA2 (s - 1) lllNat a24 b24 base sub st) :=
    fun base sub st hwf hb heq hinv => by simpa [wA2] using wA_step_sound (d := 1) (w := wA1) hw1 base sub st hwf hb heq hinv
  have hw3 : ∀ base sub st, sub.WF 3 → base + 64 ≤ 256 → (∀ j < 64, e4Sem 3 sub j = e4Sem 4 t (base + j)) →
      SweepADRInv s lllNat g t m0 u dotP0 dotM0 base st →
      SweepADRInv s lllNat g t m0 u dotP0 dotM0 (base + 64) (wA3 (s - 1) lllNat a24 b24 base sub st) :=
    fun base sub st hwf hb heq hinv => by simpa [wA3] using wA_step_sound (d := 2) (w := wA2) hw2 base sub st hwf hb heq hinv
  have hinit : SweepADRInv s lllNat g t m0 u dotP0 dotM0 0 (some ⟨0, 0, 0, 0, 0, dotP0, dotM0, m0⟩) :=
    ⟨hm0, by dsimp; omega, Or.inl rfl, Or.inl rfl, fun _ => by simp, fun _ => by simp, fun h => by dsimp at h; omega, fun _ _ h => by simp at h, by simp, by simp⟩
  have hw4 : SweepADRInv s lllNat g t m0 u dotP0 dotM0 256 (wA4 (s - 1) lllNat a24 b24 t (some ⟨0, 0, 0, 0, 0, dotP0, dotM0, m0⟩)) := by
    have h := wA_step_sound (d := 3) (w := wA3) hw3 0 t (some ⟨0, 0, 0, 0, 0, dotP0, dotM0, m0⟩) ht (by omega) (fun j _ => by simp) hinit
    cases t with
    | zero => simpa [wA4] using h
    | leaf _ _ _ _ => exact ht.elim
    | node c0 c1 c2 c3 =>
      have hnot : Nat.blt (s - 1) 0 = false := nat_blt_false' (by omega)
      simpa [wA4, hnot] using h
  have hfinish : ∀ (hsum0 : ∑ j ∈ Finset.range s, (-e4Coeff t j) = 0) (hwF : mF.WF 4)
      (hdotF : ((dotPF : Int) - (dotMF : Int)) - ((dotP0 : Int) - (dotM0 : Int)) = (∑ k ∈ Finset.range (s - 1), e4Q t k) * (lllNat : Int))
      (hmgnF : (∑ k ∈ Finset.range (s - 1), ((mgnLVal mF k - mgnLVal m0 k : Int) : ℝ) * lllSlackR lllNat u k) / 16777216 ≤
        g * (∑ k ∈ Finset.range (s - 1), (e4Q t k : ℝ) * lllSlackR lllNat u k)),
      mF.WF 4 ∧ ∃ slk : ℝ,
        -(e4LinVal s t u) = (((dotPF : ℝ) - (dotMF : ℝ)) - ((dotP0 : ℝ) - (dotM0 : ℝ))) / 16777216 - slk ∧
        (∑ k ∈ Finset.range (s - 1), ((mgnLVal mF k - mgnLVal m0 k : Int) : ℝ) * lllSlackR lllNat u k) / 16777216 ≤ g * slk := by
    intro hsum0 hwF hdotF hmgnF
    refine ⟨hwF, ∑ k ∈ Finset.range (s - 1), (e4Q t k : ℝ) * lllSlackR lllNat u k, ?_, hmgnF⟩
    have htele := abel_tele_neg hs1 (e4Coeff t) u hsum0
    change -(e4LinVal s t u) = ∑ k ∈ Finset.range (s - 1), (e4Q t k : ℝ) * (u k - u (k + 1)) at htele
    have hdotR : (((dotPF : ℝ) - (dotMF : ℝ)) - ((dotP0 : ℝ) - (dotM0 : ℝ))) =
        (∑ k ∈ Finset.range (s - 1), (e4Q t k : ℝ)) * (lllNat : ℝ) := by
      have : ((((dotPF : Int) - (dotMF : Int)) - ((dotP0 : Int) - (dotM0 : Int)) : Int) : ℝ) =
          (((∑ k ∈ Finset.range (s - 1), e4Q t k) * (lllNat : Int) : Int) : ℝ) := by exact_mod_cast hdotF
      push_cast at this; exact this
    have hrew : ∑ k ∈ Finset.range (s - 1), (e4Q t k : ℝ) * lllSlackR lllNat u k =
        ((∑ k ∈ Finset.range (s - 1), (e4Q t k : ℝ)) * (lllNat : ℝ)) / 16777216 -
        ∑ k ∈ Finset.range (s - 1), (e4Q t k : ℝ) * (u k - u (k + 1)) := by
      unfold lllSlackR
      have h1 : ∀ k ∈ Finset.range (s - 1), (e4Q t k : ℝ) * ((lllNat : ℝ) / 16777216 - (u k - u (k + 1))) =
          (e4Q t k : ℝ) * ((lllNat : ℝ) / 16777216) - (e4Q t k : ℝ) * (u k - u (k + 1)) := fun k _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    linarith
  unfold sweepE4ADR at hchk; simp only [nat_sub_eq] at hchk
  cases hres : wA4 (s - 1) lllNat a24 b24 t (some ⟨0, 0, 0, 0, 0, dotP0, dotM0, m0⟩) with
  | none => rw [hres] at hchk; simp at hchk
  | some st =>
    rw [hres] at hchk hw4; dsimp only [] at hchk
    rcases hw4 with ⟨hwm, hcur, hnormR, hnormQ, hrun, hq, hdone, hzero, hdot, hmgn⟩
    by_cases hle : st.cur ≤ s - 1
    · rw [Nat.ble_eq_true_of_le hle] at hchk; dsimp only [] at hchk
      set L := s - 1 - st.cur
      have hcurL : st.cur + L = s - 1 := by omega
      have hgap := jumpSignedGap_sound (s := s) (lllNat := lllNat) (a24 := a24) (b24 := b24)
        (cur := st.cur) (L := L) (runP := st.runP) (runM := st.runM) (qP := st.qP) (qM := st.qM)
        (dotP := st.dotP) (dotM := st.dotM) (t := t) (mgnL := st.mgnL) (u := u) (g := g)
        hs255 (by omega) hwm hnormR hnormQ hlll hgLo hgHi (hrun (by omega)) (hq (by omega))
        (fun x hx1 hx2 => hzero x hx1 (by omega))
      set gres := jumpSignedGap lllNat a24 b24 st.cur L st.runP st.runM st.qP st.qM st.dotP st.dotM st.mgnL
      rcases gres with ⟨qBP, qBM, dotP1, dotM1, mgnL1⟩
      rcases hgap with ⟨hwm1, _, hrun_l, hq_l, hdot_gap, hmgn_gap⟩
      dsimp only [] at hwm1 hrun_l hq_l hdot_gap hmgn_gap
      rw [hcurL] at hrun_l hq_l hdot_gap hmgn_gap
      cases hbq : Nat.beq (Nat.add qBP st.runM) (Nat.add qBM st.runP)
      · rw [hbq] at hchk; simp at hchk
      · rw [hbq] at hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hchk
        rcases hchk with ⟨rfl, rfl, rfl⟩
        have heq0 : qBP + st.runM = qBM + st.runP := Nat.eq_of_beq_eq_true hbq
        have hzLast := hzero (s - 1) (by omega) (by omega)
        have hsum0 : ∑ j ∈ Finset.range s, (-e4Coeff t j) = 0 := by
          rw [show s = (s - 1) + 1 by omega, Finset.sum_range_succ, ← hq_l]
          unfold e4Coeff; rw [hzLast.1, zero_add, Finset.sum_range_succ, hrun_l, hzLast.2, add_zero]
          have heq0I : (qBP : Int) + (st.runM : Int) = (qBM : Int) + (st.runP : Int) := by exact_mod_cast heq0
          omega
        have hsp : Finset.range (s - 1) = Finset.range st.cur ∪ Finset.Ico st.cur (s - 1) := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range st.cur) (Finset.Ico st.cur (s - 1)) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [show min st.cur (s - 1) = st.cur by omega] at hdot hmgn
        have hdotF : ((dotP1 : Int) - (dotM1 : Int)) - ((dotP0 : Int) - (dotM0 : Int)) =
            (∑ k ∈ Finset.range (s - 1), e4Q t k) * (lllNat : Int) := by
          rw [hsp, Finset.sum_union hdisj, add_mul]; linarith only [hdot, hdot_gap]
        have hmgnF : (∑ k ∈ Finset.range (s - 1), ((mgnLVal mgnL1 k - mgnLVal m0 k : Int) : ℝ) * lllSlackR lllNat u k) / 16777216 ≤
            g * (∑ k ∈ Finset.range (s - 1), (e4Q t k : ℝ) * lllSlackR lllNat u k) := by
          have hm_sp :
              ∑ k ∈ Finset.range (s - 1), ((mgnLVal mgnL1 k - mgnLVal m0 k : Int) : ℝ) * lllSlackR lllNat u k =
              (∑ k ∈ Finset.range (s - 1), ((mgnLVal st.mgnL k - mgnLVal m0 k : Int) : ℝ) * lllSlackR lllNat u k) +
              (∑ k ∈ Finset.range (s - 1), ((mgnLVal mgnL1 k - mgnLVal st.mgnL k : Int) : ℝ) * lllSlackR lllNat u k) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
          have hrhs : g * (∑ k ∈ Finset.range (s - 1), (e4Q t k : ℝ) * lllSlackR lllNat u k) =
              g * (∑ k ∈ Finset.range st.cur, (e4Q t k : ℝ) * lllSlackR lllNat u k) +
              g * (∑ k ∈ Finset.Ico st.cur (s - 1), (e4Q t k : ℝ) * lllSlackR lllNat u k) := by
            rw [hsp, Finset.sum_union hdisj, mul_add]
          linarith only [hm_sp, hrhs, hmgn, hmgn_gap]
        exact hfinish hsum0 hwm1 hdotF hmgnF
    · rw [nat_ble_false' hle] at hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl, rfl⟩
      have hcurs : st.cur = s := by omega
      rw [show min st.cur (s - 1) = s - 1 by omega] at hdot hmgn
      exact hfinish (hdone hcurs) hwm hdot hmgn

-- =====================================================================
-- 3C. Plain `Nat.rec` `lam0` Sweep Integrating `Δ²` `mgnLll` (ZERO `Nat.brecOn`!)
-- =====================================================================

structure Lam0State where
  runP  : Nat
  runM  : Nat
  qP    : Nat
  qM    : Nat
  mRunP : Nat
  mRunM : Nat
  mValP : Nat
  mValM : Nat
  dotP  : Nat
  dotM  : Nat

def sweepE4Lam0Step (s lllNat : Nat) (t0 mgnL : E4Tree) (k : Nat) (stOpt : Option Lam0State) :
    Option Lam0State :=
  match stOpt with
  | none => none
  | some st =>
      let (pP, pM, dP, dM) := e4Get4 t0 k
      let rP1 := Nat.add st.runP dP
      let rM1 := Nat.add st.runM dM
      let (runP', runM') := match Nat.ble rM1 rP1 with
        | true => (Nat.sub rP1 rM1, 0) | false => (0, Nat.sub rM1 rP1)
      let qP1 := Nat.add (Nat.add st.qP pM) runM'
      let qM1 := Nat.add (Nat.add st.qM pP) runP'
      let (qP', qM') := match Nat.ble qM1 qP1 with
        | true => (Nat.sub qP1 qM1, 0) | false => (0, Nat.sub qM1 qP1)
      match Nat.beq (Nat.add k 1) s with
      | true =>
          match Nat.beq qP' qM' with
          | true => some ⟨runP', runM', 0, 0, st.mRunP, st.mRunM, st.mValP, st.mValM, st.dotP, st.dotM⟩
          | false => none
      | false =>
          let (mpP, mpM, mdP, mdM) := e4Get4 mgnL k
          let mrP1 := Nat.add st.mRunP mdP
          let mrM1 := Nat.add st.mRunM mdM
          let (mRunP', mRunM') := match Nat.ble mrM1 mrP1 with
            | true => (Nat.sub mrP1 mrM1, 0) | false => (0, Nat.sub mrM1 mrP1)
          let mvP1 := Nat.add (Nat.add st.mValP mpP) mRunP'
          let mvM1 := Nat.add (Nat.add st.mValM mpM) mRunM'
          let (mValP', mValM') := match Nat.ble mvM1 mvP1 with
            | true => (Nat.sub mvP1 mvM1, 0) | false => (0, Nat.sub mvM1 mvP1)
          match Nat.beq qM' 0 with
          | true =>
              match Nat.ble mValM' (Nat.add mValP' (Nat.mul 16777216 qP')) with
              | true => some ⟨runP', runM', qP', 0, mRunP', mRunM', mValP', mValM',
                  Nat.add st.dotP (Nat.mul qP' lllNat), st.dotM⟩
              | false => none
          | false =>
              match Nat.ble (Nat.add mValM' (Nat.mul 16777216 qM')) mValP' with
              | true => some ⟨runP', runM', 0, qM', mRunP', mRunM', mValP', mValM',
                  st.dotP, Nat.add st.dotM (Nat.mul qM' lllNat)⟩
              | false => none

def sweepE4Lam0Aux (s lllNat : Nat) (t0 mgnL : E4Tree) (dotP dotM : Nat) (n : Nat) : Option Lam0State :=
  Nat.rec (motive := fun _ => Option Lam0State)
    (some ⟨0, 0, 0, 0, 0, 0, 0, 0, dotP, dotM⟩)
    (fun k acc => sweepE4Lam0Step s lllNat t0 mgnL k acc)
    n

def sweepE4Lam0 (s lllNat : Nat) (t0 mgnL : E4Tree) (dotP dotM : Nat) : Option (Nat × Nat) :=
  match sweepE4Lam0Aux s lllNat t0 mgnL dotP dotM s with
  | some st => some (st.dotP, st.dotM)
  | none => none

private def Lam0Inv (s lllNat : Nat) (t0 mgnL : E4Tree) (u : Nat → ℝ) (dotP0 dotM0 n : Nat) :
    Option Lam0State → Prop
  | none => True
  | some st =>
      (n < s → (st.runP : Int) - (st.runM : Int) = ∑ r ∈ Finset.range n, e4Df t0 r) ∧
      (n < s → (st.qP : Int) - (st.qM : Int) = ∑ j ∈ Finset.range n, (-e4Coeff t0 j)) ∧
      (n < s → (st.mRunP : Int) - (st.mRunM : Int) = ∑ r ∈ Finset.range n, e4Df mgnL r) ∧
      (n < s → (st.mValP : Int) - (st.mValM : Int) = ∑ i ∈ Finset.range n, e4Coeff mgnL i) ∧
      (n = s → ∑ j ∈ Finset.range s, (-e4Coeff t0 j) = 0) ∧
      ∑ k ∈ Finset.range (min n (s - 1)), (e4Q t0 k : ℝ) * (u k - u (k + 1)) ≤
        (((st.dotP : ℝ) - (st.dotM : ℝ)) - ((dotP0 : ℝ) - (dotM0 : ℝ))) / 16777216 +
        (∑ k ∈ Finset.range (min n (s - 1)), (mgnLVal mgnL k : ℝ) * lllSlackR lllNat u k) / 16777216

private lemma sweepE4Lam0Aux_inv {s lllNat dotP0 dotM0 : Nat} {t0 mgnL : E4Tree} {u : Nat → ℝ}
    (hs1 : 1 ≤ s) (hs255 : s ≤ 255)
    (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216) :
    ∀ n ≤ s, Lam0Inv s lllNat t0 mgnL u dotP0 dotM0 n (sweepE4Lam0Aux s lllNat t0 mgnL dotP0 dotM0 n) := by
  intro n
  induction n with
  | zero =>
    intro _; exact ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp, fun _ => by simp, fun h => by omega, by simp⟩
  | succ k ih =>
    intro hks
    have hprev := ih (by omega)
    change Lam0Inv s lllNat t0 mgnL u dotP0 dotM0 (k + 1)
      (sweepE4Lam0Step s lllNat t0 mgnL k (sweepE4Lam0Aux s lllNat t0 mgnL dotP0 dotM0 k))
    cases hst : sweepE4Lam0Aux s lllNat t0 mgnL dotP0 dotM0 k with
    | none => simp [sweepE4Lam0Step, Lam0Inv]
    | some st =>
      rw [hst] at hprev
      rcases hprev with ⟨hrun, hq, hmrun, hmval, _, hsum⟩
      have hklt : k < s := by omega
      unfold sweepE4Lam0Step; dsimp only []
      have hg0 := e4Get4_spec t0 k (by omega)
      have hpt0 : ((e4Get4 t0 k).1 : Int) - ((e4Get4 t0 k).2.1 : Int) = e4Pt t0 k := congrArg Prod.fst hg0
      have hdf0 : ((e4Get4 t0 k).2.2.1 : Int) - ((e4Get4 t0 k).2.2.2 : Int) = e4Df t0 k := congrArg Prod.snd hg0
      have hrN := norm_pair_eq (st.runP + (e4Get4 t0 k).2.2.1) (st.runM + (e4Get4 t0 k).2.2.2)
      set rN := match Nat.ble (Nat.add st.runM (e4Get4 t0 k).2.2.2) (Nat.add st.runP (e4Get4 t0 k).2.2.1) with
        | true => (Nat.sub (Nat.add st.runP (e4Get4 t0 k).2.2.1) (Nat.add st.runM (e4Get4 t0 k).2.2.2), 0)
        | false => (0, Nat.sub (Nat.add st.runM (e4Get4 t0 k).2.2.2) (Nat.add st.runP (e4Get4 t0 k).2.2.1))
      have hrun' : (rN.1 : Int) - (rN.2 : Int) = ∑ r ∈ Finset.range (k + 1), e4Df t0 r := by
        rw [Finset.sum_range_succ, ← hrun hklt, ← hdf0]
        have h1 := hrN.1; dsimp [rN] at h1 ⊢; rw [h1]; push_cast; ring
      have hqN := norm_pair_eq (st.qP + (e4Get4 t0 k).2.1 + rN.2) (st.qM + (e4Get4 t0 k).1 + rN.1)
      set qN := match Nat.ble (Nat.add (Nat.add st.qM (e4Get4 t0 k).1) rN.1) (Nat.add (Nat.add st.qP (e4Get4 t0 k).2.1) rN.2) with
        | true => (Nat.sub (Nat.add (Nat.add st.qP (e4Get4 t0 k).2.1) rN.2) (Nat.add (Nat.add st.qM (e4Get4 t0 k).1) rN.1), 0)
        | false => (0, Nat.sub (Nat.add (Nat.add st.qM (e4Get4 t0 k).1) rN.1) (Nat.add (Nat.add st.qP (e4Get4 t0 k).2.1) rN.2))
      have hq' : (qN.1 : Int) - (qN.2 : Int) = ∑ j ∈ Finset.range (k + 1), (-e4Coeff t0 j) := by
        rw [Finset.sum_range_succ, ← hq hklt]; unfold e4Coeff; rw [← hpt0, ← hrun']
        have h1 := hqN.1; dsimp [qN] at h1 ⊢; rw [h1]; push_cast; ring
      by_cases hlast : k + 1 = s
      · rw [show Nat.beq (Nat.add k 1) s = true by rw [nat_add_eq, hlast]; exact Nat.beq_refl _]
        cases hbq : Nat.beq qN.1 qN.2
        · trivial
        · dsimp only [Lam0Inv]
          have heq0 : qN.1 = qN.2 := Nat.eq_of_beq_eq_true hbq
          refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun _ => by rw [← hlast, ← hq', heq0]; simp, ?_⟩
          rw [show min (k + 1) (s - 1) = min k (s - 1) by omega]; exact hsum
      · rw [show Nat.beq (Nat.add k 1) s = false from nat_beq_false' hlast]
        have hks1 : k < s - 1 := by omega
        have hsk_nn : 0 ≤ lllSlackR lllNat u k := by unfold lllSlackR; linarith [hlll k hks1]
        have hgM := e4Get4_spec mgnL k (by omega)
        have hptM : ((e4Get4 mgnL k).1 : Int) - ((e4Get4 mgnL k).2.1 : Int) = e4Pt mgnL k := congrArg Prod.fst hgM
        have hdfM : ((e4Get4 mgnL k).2.2.1 : Int) - ((e4Get4 mgnL k).2.2.2 : Int) = e4Df mgnL k := congrArg Prod.snd hgM
        have hmrN := norm_pair_eq (st.mRunP + (e4Get4 mgnL k).2.2.1) (st.mRunM + (e4Get4 mgnL k).2.2.2)
        set mrN := match Nat.ble (Nat.add st.mRunM (e4Get4 mgnL k).2.2.2) (Nat.add st.mRunP (e4Get4 mgnL k).2.2.1) with
          | true => (Nat.sub (Nat.add st.mRunP (e4Get4 mgnL k).2.2.1) (Nat.add st.mRunM (e4Get4 mgnL k).2.2.2), 0)
          | false => (0, Nat.sub (Nat.add st.mRunM (e4Get4 mgnL k).2.2.2) (Nat.add st.mRunP (e4Get4 mgnL k).2.2.1))
        have hmrun' : (mrN.1 : Int) - (mrN.2 : Int) = ∑ r ∈ Finset.range (k + 1), e4Df mgnL r := by
          rw [Finset.sum_range_succ, ← hmrun hklt, ← hdfM]
          have h1 := hmrN.1; dsimp [mrN] at h1 ⊢; rw [h1]; push_cast; ring
        have hmvN := norm_pair_eq (st.mValP + (e4Get4 mgnL k).1 + mrN.1) (st.mValM + (e4Get4 mgnL k).2.1 + mrN.2)
        set mvN := match Nat.ble (Nat.add (Nat.add st.mValM (e4Get4 mgnL k).2.1) mrN.2) (Nat.add (Nat.add st.mValP (e4Get4 mgnL k).1) mrN.1) with
          | true => (Nat.sub (Nat.add (Nat.add st.mValP (e4Get4 mgnL k).1) mrN.1) (Nat.add (Nat.add st.mValM (e4Get4 mgnL k).2.1) mrN.2), 0)
          | false => (0, Nat.sub (Nat.add (Nat.add st.mValM (e4Get4 mgnL k).2.1) mrN.2) (Nat.add (Nat.add st.mValP (e4Get4 mgnL k).1) mrN.1))
        have hmval' : (mvN.1 : Int) - (mvN.2 : Int) = ∑ i ∈ Finset.range (k + 1), e4Coeff mgnL i := by
          rw [Finset.sum_range_succ, ← hmval hklt]; unfold e4Coeff; rw [← hptM, ← hmrun']
          have h1 := hmvN.1; dsimp [mvN] at h1 ⊢; rw [h1]; push_cast; ring
        have hmgn_k : mgnLVal mgnL k = (mvN.1 : Int) - (mvN.2 : Int) := hmval'.symm
        rw [show min k (s - 1) = k by omega] at hsum
        by_cases hqm0 : qN.2 = 0
        · rw [show Nat.beq qN.2 0 = true by rw [hqm0]; rfl]
          cases hge : Nat.ble mvN.2 (Nat.add mvN.1 (Nat.mul 16777216 qN.1))
          · trivial
          · dsimp only [Lam0Inv]
            have hleN : mvN.2 ≤ mvN.1 + 16777216 * qN.1 := Nat.le_of_ble_eq_true hge
            have hqek : e4Q t0 k = (qN.1 : Int) := by unfold e4Q; rw [← hq', hqm0]; simp
            refine ⟨fun _ => hrun', fun _ => by simpa [hqm0] using hq', fun _ => hmrun', fun _ => hmval', fun h => by omega, ?_⟩
            rw [show min (k + 1) (s - 1) = k + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, hqek, hmgn_k]
            have hcomb_nn : 0 ≤ (((mvN.1 : ℝ) - (mvN.2 : ℝ)) + 16777216 * (qN.1 : ℝ)) * lllSlackR lllNat u k := by
              refine mul_nonneg ?_ hsk_nn
              have : (mvN.2 : ℝ) ≤ (mvN.1 : ℝ) + 16777216 * (qN.1 : ℝ) := by exact_mod_cast hleN
              linarith
            have hterm : ((qN.1 : Int) : ℝ) * (u k - u (k + 1)) ≤
                ((qN.1 : ℝ) * (lllNat : ℝ)) / 16777216 + (((mvN.1 : Int) - (mvN.2 : Int) : Int) : ℝ) * lllSlackR lllNat u k / 16777216 := by
              unfold lllSlackR at hcomb_nn ⊢; push_cast at hcomb_nn ⊢; linarith only [hcomb_nn]
            simp only [nat_add_eq, nat_mul_eq]; push_cast at hsum hterm ⊢; linarith only [hsum, hterm]
        · rw [nat_beq_false' hqm0]
          have hqp0 : qN.1 = 0 := hqN.2.resolve_right hqm0
          cases hge : Nat.ble (Nat.add mvN.2 (Nat.mul 16777216 qN.2)) mvN.1
          · trivial
          · dsimp only [Lam0Inv]
            have hleN : mvN.2 + 16777216 * qN.2 ≤ mvN.1 := Nat.le_of_ble_eq_true hge
            have hqek : e4Q t0 k = -(qN.2 : Int) := by unfold e4Q; rw [← hq', hqp0]; simp
            refine ⟨fun _ => hrun', fun _ => by simpa [hqp0] using hq', fun _ => hmrun', fun _ => hmval', fun h => by omega, ?_⟩
            rw [show min (k + 1) (s - 1) = k + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, hqek, hmgn_k]
            have hcomb_nn : 0 ≤ (((mvN.1 : ℝ) - (mvN.2 : ℝ)) - 16777216 * (qN.2 : ℝ)) * lllSlackR lllNat u k := by
              refine mul_nonneg ?_ hsk_nn
              have : (mvN.2 : ℝ) + 16777216 * (qN.2 : ℝ) ≤ (mvN.1 : ℝ) := by exact_mod_cast hleN
              linarith
            have hterm : (-(qN.2 : Int) : ℝ) * (u k - u (k + 1)) ≤
                -((qN.2 : ℝ) * (lllNat : ℝ)) / 16777216 + (((mvN.1 : Int) - (mvN.2 : Int) : Int) : ℝ) * lllSlackR lllNat u k / 16777216 := by
              unfold lllSlackR at hcomb_nn ⊢; push_cast at hcomb_nn ⊢; linarith only [hcomb_nn]
            simp only [nat_add_eq, nat_mul_eq]; push_cast at hsum hterm ⊢; linarith only [hsum, hterm]

private lemma sweepE4Lam0_sound {s lllNat dotP0 dotM0 dotPF dotMF : Nat} {t0 mgnL : E4Tree} {u : Nat → ℝ}
    (hs1 : 1 ≤ s) (hs255 : s ≤ 255)
    (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216)
    (hchk : sweepE4Lam0 s lllNat t0 mgnL dotP0 dotM0 = some (dotPF, dotMF)) :
    -(e4LinVal s t0 u) ≤
      (((dotPF : ℝ) - (dotMF : ℝ)) - ((dotP0 : ℝ) - (dotM0 : ℝ))) / 16777216 +
      (∑ k ∈ Finset.range (s - 1), (mgnLVal mgnL k : ℝ) * lllSlackR lllNat u k) / 16777216 := by
  unfold sweepE4Lam0 at hchk
  have hinv := sweepE4Lam0Aux_inv (dotP0 := dotP0) (dotM0 := dotM0) (t0 := t0) (mgnL := mgnL) hs1 hs255 hlll s le_rfl
  cases haux : sweepE4Lam0Aux s lllNat t0 mgnL dotP0 dotM0 s with
  | none => rw [haux] at hchk; simp at hchk
  | some st =>
    rw [haux] at hchk hinv
    simp only [Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    have htele := abel_tele_neg hs1 (e4Coeff t0) u (hinv.2.2.2.2.1 rfl)
    change -(e4LinVal s t0 u) = ∑ k ∈ Finset.range (s - 1), (e4Q t0 k : ℝ) * (u k - u (k + 1)) at htele
    have hle := hinv.2.2.2.2.2
    rw [show min s (s - 1) = s - 1 by omega] at hle
    linarith

/-! ## Section 4: `foldLamPos`, `foldLamNeg`, `foldInlineNonneg`, and Discovery #1 (`ShiftReduceCert`) -/

private noncomputable def rowSlackR (s : Nat) (cuts : List (Nat × Bool × Nat)) (rt : Row4Tree)
    (u : Nat → ℝ) (r : Nat) : ℝ :=
  match r5Get5 rt r with
  | some (row, rhsP, rhsM) => ((rhsP : ℝ) - (rhsM : ℝ)) / 16777216 - polyRowVal s cuts u row
  | none => 0

private lemma rowSlackR_nonneg {s : Nat} {cuts : List (Nat × Bool × Nat)} {rt : Row4Tree} {u : Nat → ℝ}
    (hrt : rt.AllValid (fun p => RowValidNat s cuts u p.1 p.2.1 p.2.2)) (r : Nat) :
    0 ≤ rowSlackR s cuts rt u r := by
  unfold rowSlackR
  cases h : r5Get5 rt r with
  | none => exact le_refl 0
  | some p =>
    rcases p with ⟨row, rhsP, rhsM⟩
    have hv := r5Get5_valid hrt h
    linarith [hv.1]

/-- Fold positive multipliers `lamPos : List (Nat × Nat)` into `E4Tree` + `M5Tree` (skips `mgn` if `wPos = 0`). -/
def foldLamPos (s : Nat) (cuts : List (Nat × Bool × Nat)) (rt : Row4Tree) (wPos : Nat) :
    List (Nat × Nat) → E4Tree → Nat → Nat → M5Tree → Option (E4Tree × Nat × Nat × M5Tree)
  | [], acc, dotP, dotM, mgn => some (acc, dotP, dotM, mgn)
  | (rIdx, v) :: rest, acc, dotP, dotM, mgn =>
      match Nat.blt rIdx 1024 with
      | true =>
          match r5Get5 rt rIdx with
          | some (row, rhsP, rhsM) =>
              let acc' := addRowE4Pos s cuts row v acc
              let dotP' := Nat.add dotP (Nat.mul v rhsP)
              let dotM' := Nat.add dotM (Nat.mul v rhsM)
              let mgn' := match Nat.beq wPos 0 with | true => mgn | false => m5AddP5 mgn rIdx (Nat.mul wPos v)
              foldLamPos s cuts rt wPos rest acc' dotP' dotM' mgn'
          | none => none
      | false => none

/-- Fold negative multipliers `lamNeg : List (Nat × Nat)` into `E4Tree` + `M5Tree`. -/
def foldLamNeg (s : Nat) (cuts : List (Nat × Bool × Nat)) (rt : Row4Tree) (wNeg : Nat) :
    List (Nat × Nat) → E4Tree → Nat → Nat → M5Tree → Option (E4Tree × Nat × Nat × M5Tree)
  | [], acc, dotP, dotM, mgn => some (acc, dotP, dotM, mgn)
  | (rIdx, v) :: rest, acc, dotP, dotM, mgn =>
      match Nat.blt rIdx 1024 with
      | true =>
          match r5Get5 rt rIdx with
          | some (row, rhsP, rhsM) =>
              let acc' := addRowE4Neg s cuts row v acc
              let dotP' := Nat.add dotP (Nat.mul v rhsM)
              let dotM' := Nat.add dotM (Nat.mul v rhsP)
              let mgn' := match Nat.beq wNeg 0 with | true => mgn | false => m5AddM5 mgn rIdx (Nat.mul wNeg v)
              foldLamNeg s cuts rt wNeg rest acc' dotP' dotM' mgn'
          | none => none
      | false => none

private lemma foldLamPos_spec {s : Nat} (hs : s ≤ 255) {cuts : List (Nat × Bool × Nat)}
    {rt : Row4Tree} {u : Nat → ℝ}
    (hrt : rt.AllValid (fun p => RowValidNat s cuts u p.1 p.2.1 p.2.2))
    {wPos : Nat} {g : ℝ} (hgLo : (wPos : ℝ) ≤ g) :
    ∀ (lam : List (Nat × Nat)) (acc acc' : E4Tree) (dotP dotP' dotM dotM' : Nat) (mgn mgn' : M5Tree),
      acc.WF 4 → mgn.WF 5 →
      foldLamPos s cuts rt wPos lam acc dotP dotM mgn = some (acc', dotP', dotM', mgn') →
      acc'.WF 4 ∧ mgn'.WF 5 ∧
      ∃ slk : ℝ,
        e4LinVal s acc' u - e4LinVal s acc u =
          (((dotP' : ℝ) - (dotM' : ℝ)) - ((dotP : ℝ) - (dotM : ℝ))) / 16777216 - slk ∧
        ∑ r ∈ Finset.range 1024, ((m5Val mgn' r - m5Val mgn r : Int) : ℝ) * rowSlackR s cuts rt u r ≤
          g * slk
  | [], acc, acc', dotP, dotP', dotM, dotM', mgn, mgn', h1, h2, h => by
      simp only [foldLamPos, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨h1, h2, 0, by simp, by simp⟩
  | (rIdx, v) :: rest, acc, acc', dotP, dotP', dotM, dotM', mgn, mgn', h1, h2, h => by
      unfold foldLamPos at h
      by_cases hr : rIdx < 1024
      · rw [nat_blt_true' hr] at h
        cases hget : r5Get5 rt rIdx with
        | none => rw [hget] at h; simp at h
        | some p =>
          rcases p with ⟨row, rhsP, rhsM⟩; rw [hget] at h
          have hv := r5Get5_valid hrt hget
          obtain ⟨hw1', hlin_step⟩ := addRowE4Pos_sound hs hv v h1
          set mgn1 := match Nat.beq wPos 0 with | true => mgn | false => m5AddP5 mgn rIdx (Nat.mul wPos v)
          have hmgn1 : mgn1.WF 5 ∧ ∀ r < 1024, m5Val mgn1 r = if r = rIdx then m5Val mgn r + ((wPos * v : Nat) : Int) else m5Val mgn r := by
            dsimp only [mgn1]
            by_cases hw0 : wPos = 0
            · rw [hw0]; simp [h2]
            · rw [nat_beq_false' hw0]; exact m5AddP5_spec mgn rIdx (wPos * v) h2 hr
          obtain ⟨h1f, h2f, slk_r, hlin_r, hmgn_r⟩ :=
            foldLamPos_spec hs hrt hgLo rest (addRowE4Pos s cuts row v acc) acc'
              (dotP + v * rhsP) dotP' (dotM + v * rhsM) dotM' mgn1 mgn' hw1' hmgn1.1 h
          have hs_eq : rowSlackR s cuts rt u rIdx = ((rhsP : ℝ) - (rhsM : ℝ)) / 16777216 - polyRowVal s cuts u row := by
            unfold rowSlackR; rw [hget]
          have hs_nn := rowSlackR_nonneg hrt rIdx
          have hsum_step :
              ∑ r ∈ Finset.range 1024, ((m5Val mgn' r - m5Val mgn r : Int) : ℝ) * rowSlackR s cuts rt u r =
              ((wPos * v : Nat) : ℝ) * rowSlackR s cuts rt u rIdx +
              ∑ r ∈ Finset.range 1024, ((m5Val mgn' r - m5Val mgn1 r : Int) : ℝ) * rowSlackR s cuts rt u r := by
            have hpt : ∀ r ∈ Finset.range 1024,
                ((m5Val mgn' r - m5Val mgn r : Int) : ℝ) * rowSlackR s cuts rt u r =
                (if r = rIdx then ((wPos * v : Nat) : ℝ) * rowSlackR s cuts rt u r else 0) +
                ((m5Val mgn' r - m5Val mgn1 r : Int) : ℝ) * rowSlackR s cuts rt u r := fun r hr' => by
              rw [hmgn1.2 r (Finset.mem_range.mp hr')]; split_ifs <;> push_cast <;> ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
            congr 1; rw [Finset.sum_eq_single rIdx] <;> [simp; (intro r _ hne; simp [hne]); (intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot)]
          refine ⟨h1f, h2f, (v : ℝ) * rowSlackR s cuts rt u rIdx + slk_r, ?_, ?_⟩
          · rw [hs_eq]; push_cast at hlin_r ⊢; linarith
          · rw [hsum_step]
            have hm1 : ((wPos * v : Nat) : ℝ) * rowSlackR s cuts rt u rIdx ≤ g * ((v : ℝ) * rowSlackR s cuts rt u rIdx) := by
              push_cast; have := mul_le_mul_of_nonneg_right hgLo (mul_nonneg (Nat.cast_nonneg v) hs_nn); linarith
            linarith
      · rw [nat_blt_false' hr] at h; simp at h

private lemma foldLamNeg_spec {s : Nat} (hs : s ≤ 255) {cuts : List (Nat × Bool × Nat)}
    {rt : Row4Tree} {u : Nat → ℝ}
    (hrt : rt.AllValid (fun p => RowValidNat s cuts u p.1 p.2.1 p.2.2))
    {wNeg : Nat} {g : ℝ} (hgHi : g ≤ (wNeg : ℝ)) :
    ∀ (lam : List (Nat × Nat)) (acc acc' : E4Tree) (dotP dotP' dotM dotM' : Nat) (mgn mgn' : M5Tree),
      acc.WF 4 → mgn.WF 5 →
      foldLamNeg s cuts rt wNeg lam acc dotP dotM mgn = some (acc', dotP', dotM', mgn') →
      acc'.WF 4 ∧ mgn'.WF 5 ∧
      ∃ slk : ℝ,
        e4LinVal s acc' u - e4LinVal s acc u =
          (((dotP' : ℝ) - (dotM' : ℝ)) - ((dotP : ℝ) - (dotM : ℝ))) / 16777216 - slk ∧
        ∑ r ∈ Finset.range 1024, ((m5Val mgn' r - m5Val mgn r : Int) : ℝ) * rowSlackR s cuts rt u r ≤
          g * slk
  | [], acc, acc', dotP, dotP', dotM, dotM', mgn, mgn', h1, h2, h => by
      simp only [foldLamNeg, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨h1, h2, 0, by simp, by simp⟩
  | (rIdx, v) :: rest, acc, acc', dotP, dotP', dotM, dotM', mgn, mgn', h1, h2, h => by
      unfold foldLamNeg at h
      by_cases hr : rIdx < 1024
      · rw [nat_blt_true' hr] at h
        cases hget : r5Get5 rt rIdx with
        | none => rw [hget] at h; simp at h
        | some p =>
          rcases p with ⟨row, rhsP, rhsM⟩; rw [hget] at h
          have hv := r5Get5_valid hrt hget
          obtain ⟨hw1', hlin_step⟩ := addRowE4Neg_sound hs hv v h1
          set mgn1 := match Nat.beq wNeg 0 with | true => mgn | false => m5AddM5 mgn rIdx (Nat.mul wNeg v)
          have hmgn1 : mgn1.WF 5 ∧ ∀ r < 1024, m5Val mgn1 r = if r = rIdx then m5Val mgn r - ((wNeg * v : Nat) : Int) else m5Val mgn r := by
            dsimp only [mgn1]
            by_cases hw0 : wNeg = 0
            · rw [hw0]; simp [h2]
            · rw [nat_beq_false' hw0]; exact m5AddM5_spec mgn rIdx (wNeg * v) h2 hr
          obtain ⟨h1f, h2f, slk_r, hlin_r, hmgn_r⟩ :=
            foldLamNeg_spec hs hrt hgHi rest (addRowE4Neg s cuts row v acc) acc'
              (dotP + v * rhsM) dotP' (dotM + v * rhsP) dotM' mgn1 mgn' hw1' hmgn1.1 h
          have hs_eq : rowSlackR s cuts rt u rIdx = ((rhsP : ℝ) - (rhsM : ℝ)) / 16777216 - polyRowVal s cuts u row := by
            unfold rowSlackR; rw [hget]
          have hs_nn := rowSlackR_nonneg hrt rIdx
          have hsum_step :
              ∑ r ∈ Finset.range 1024, ((m5Val mgn' r - m5Val mgn r : Int) : ℝ) * rowSlackR s cuts rt u r =
              -((wNeg * v : Nat) : ℝ) * rowSlackR s cuts rt u rIdx +
              ∑ r ∈ Finset.range 1024, ((m5Val mgn' r - m5Val mgn1 r : Int) : ℝ) * rowSlackR s cuts rt u r := by
            have hpt : ∀ r ∈ Finset.range 1024,
                ((m5Val mgn' r - m5Val mgn r : Int) : ℝ) * rowSlackR s cuts rt u r =
                (if r = rIdx then -((wNeg * v : Nat) : ℝ) * rowSlackR s cuts rt u r else 0) +
                ((m5Val mgn' r - m5Val mgn1 r : Int) : ℝ) * rowSlackR s cuts rt u r := fun r hr' => by
              rw [hmgn1.2 r (Finset.mem_range.mp hr')]; split_ifs <;> push_cast <;> ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
            congr 1; rw [Finset.sum_eq_single rIdx] <;> [simp; (intro r _ hne; simp [hne]); (intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot)]
          refine ⟨h1f, h2f, -((v : ℝ) * rowSlackR s cuts rt u rIdx) + slk_r, ?_, ?_⟩
          · rw [hs_eq]; push_cast at hlin_r ⊢; linarith
          · rw [hsum_step]
            have hm1 : -((wNeg * v : Nat) : ℝ) * rowSlackR s cuts rt u rIdx ≤ g * (-((v : ℝ) * rowSlackR s cuts rt u rIdx)) := by
              push_cast; have := mul_le_mul_of_nonneg_right hgHi (mul_nonneg (Nat.cast_nonneg v) hs_nn); linarith
            linarith
      · rw [nat_blt_false' hr] at h; simp at h

def isShiftInvariantRow : PolyRow → Bool
  | .lll _ => true
  | .trim => true
  | .primal _ _ => true
  | .dual _ _ => true
  | _ => false

/-- Inline fold of nonnegative `(PolyRow × Nat)` dual vector directly into `E4Tree`. -/
def foldInlineNonneg (s β₁ pbCap lllNat slackNat u0Max24 : Nat) (lnGb lnClamp : Nat → Nat)
    (isFullSD requireSI : Bool) (cuts : List (Nat × Bool × Nat)) :
    List (PolyRow × Nat) → E4Tree → Nat → Nat → Option (E4Tree × Nat × Nat)
  | [], acc, dotP, dotM => some (acc, dotP, dotM)
  | (row, v) :: rest, acc, dotP, dotM =>
      match !requireSI || isShiftInvariantRow row with
      | true =>
          match checkPolyRowNat s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD cuts row with
          | some (rhsP, rhsM) =>
              foldInlineNonneg s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD requireSI cuts
                rest (addRowE4Pos s cuts row v acc) (Nat.add dotP (Nat.mul v rhsP)) (Nat.add dotM (Nat.mul v rhsM))
          | none => none
      | false => none

private lemma foldInlineNonneg_sound {s β₁ pbCap lllNat slackNat u0Max24 : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD requireSI : Bool} {u : Nat → ℝ} {cuts : List (Nat × Bool × Nat)}
    (hprof : PolyProfile s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD u)
    (hcuts : CutsHold s u cuts) :
    ∀ (lam : List (PolyRow × Nat)) (acc acc' : E4Tree) (dotP dotP' dotM dotM' : Nat),
      acc.WF 4 →
      foldInlineNonneg s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD requireSI cuts lam acc dotP dotM =
        some (acc', dotP', dotM') →
      acc'.WF 4 ∧
      e4LinVal s acc' u - e4LinVal s acc u ≤
        (((dotP' : ℝ) - (dotM' : ℝ)) - ((dotP : ℝ) - (dotM : ℝ))) / 16777216
  | [], acc, acc', dotP, dotP', dotM, dotM', h1, h => by
      simp only [foldInlineNonneg, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨h1, by simp⟩
  | (row, v) :: rest, acc, acc', dotP, dotP', dotM, dotM', h1, h => by
      unfold foldInlineNonneg at h
      cases hsi : (!requireSI || isShiftInvariantRow row)
      · rw [hsi] at h; simp at h
      · rw [hsi] at h
        cases hrow : checkPolyRowNat s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD cuts row with
        | none => rw [hrow] at h; simp at h
        | some r =>
          rcases r with ⟨rhsP, rhsM⟩; rw [hrow] at h
          have hv := checkPolyRowNat_sound hprof hcuts hrow
          obtain ⟨hw1, hstep⟩ := addRowE4Pos_sound hprof.hs255 hv v h1
          obtain ⟨h1f, ih⟩ := foldInlineNonneg_sound hprof hcuts rest (addRowE4Pos s cuts row v acc) acc'
            (dotP + v * rhsP) dotP' (dotM + v * rhsM) dotM' hw1 h
          have hle := mul_le_mul_of_nonneg_left hv.1 (Nat.cast_nonneg v)
          refine ⟨h1f, ?_⟩
          push_cast at ih hstep hle ⊢; linarith

structure U0MaxRowCert where
  dU0 : Nat
  lam : List (PolyRow × Nat)

structure ShiftReduceCert where
  u0Max24 : Nat
  tail    : List U0MaxRowCert

def checkU0MaxOne (s β₁ pbCap lllNat slackNat u0Max24 m : Nat) (lnGb lnClamp : Nat → Nat)
    (isFullSD : Bool) (cert : U0MaxRowCert) : Bool :=
  Nat.blt 0 cert.dU0 &&
  let t0 := e4Add4 .zero 0 0 (Nat.mul cert.dU0 (Nat.sub m 1)) 0 0
  let t1 := e4Add4 (e4Add4 t0 1 0 0 cert.dU0 0) m 0 0 0 cert.dU0
  match foldInlineNonneg s β₁ pbCap lllNat slackNat 83886080 lnGb lnClamp isFullSD true [] cert.lam t1 0 0 with
  | some (tF, dotP, dotM) =>
      match sweepE4 s lllNat tF with
      | some lllDot =>
          Nat.ble (Nat.add dotP lllDot) (Nat.add dotM (Nat.mul (Nat.mul cert.dU0 m) (Nat.add u0Max24 (lnClamp m))))
      | none => false
  | none => false

def checkU0MaxTail (s β₁ pbCap lllNat slackNat u0Max24 : Nat) (lnGb lnClamp : Nat → Nat)
    (isFullSD : Bool) : Nat → List U0MaxRowCert → Bool
  | _, [] => true
  | m, c :: rest =>
      checkU0MaxOne s β₁ pbCap lllNat slackNat u0Max24 m lnGb lnClamp isFullSD c &&
      checkU0MaxTail s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD (Nat.add m 1) rest

/-- Plain `Nat.rec` small-prefix check `m = 2 .. n` (ZERO `Nat.brecOn`!). -/
def checkU0MaxSmall (slackNat u0Max24 : Nat) (lnGb lnClamp : Nat → Nat) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun k acc =>
      match Nat.ble 1 k with
      | false => acc
      | true => acc && Nat.ble (Nat.add (lnGb (Nat.add k 1)) slackNat) (Nat.add u0Max24 (lnClamp (Nat.add k 1))))
    n

private lemma checkU0MaxSmall_sound {slackNat u0Max24 : Nat} {lnGb lnClamp : Nat → Nat} :
    ∀ n, checkU0MaxSmall slackNat u0Max24 lnGb lnClamp n = true →
      ∀ m, 2 ≤ m → m ≤ n → lnGb m + slackNat ≤ u0Max24 + lnClamp m := by
  intro n
  induction n with
  | zero => intro _ _ hm2 hm0; omega
  | succ k ih =>
    intro h m hm2 hmk
    by_cases hk1 : 1 ≤ k
    · change (match Nat.ble 1 k with
        | false => checkU0MaxSmall slackNat u0Max24 lnGb lnClamp k
        | true => checkU0MaxSmall slackNat u0Max24 lnGb lnClamp k &&
            Nat.ble (Nat.add (lnGb (Nat.add k 1)) slackNat) (Nat.add u0Max24 (lnClamp (Nat.add k 1)))) = true at h
      rw [Nat.ble_eq_true_of_le hk1] at h
      simp only [Bool.and_eq_true, nat_add_eq] at h
      by_cases he : m = k + 1
      · subst he; exact Nat.le_of_ble_eq_true h.2
      · exact ih h.1 m hm2 (by omega)
    · omega

private lemma checkU0MaxTail_get {s β₁ pbCap lllNat slackNat u0Max24 : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD : Bool} :
    ∀ (m0 : Nat) (cs : List U0MaxRowCert),
      checkU0MaxTail s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD m0 cs = true →
      ∀ (k : Nat) (hk : k < cs.length),
        checkU0MaxOne s β₁ pbCap lllNat slackNat u0Max24 (m0 + k) lnGb lnClamp isFullSD cs[k] = true
  | _, [], _, _, hk => by simp at hk
  | m0, c :: rest, h, 0, _ => by
      unfold checkU0MaxTail at h; simp only [Bool.and_eq_true] at h; simpa using h.1
  | m0, _ :: rest, h, k + 1, hk => by
      unfold checkU0MaxTail at h; simp only [Bool.and_eq_true, nat_add_eq] at h
      have ih := checkU0MaxTail_get (m0 + 1) rest h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

def checkShiftReduceCert (s β₁ pbCap lllNat slackNat : Nat) (lnGb lnClamp : Nat → Nat)
    (isFullSD : Bool) (sc : ShiftReduceCert) : Bool :=
  Nat.ble β₁ s && Nat.ble s 255 &&
  Nat.beq sc.tail.length (Nat.sub s β₁) &&
  checkU0MaxSmall slackNat sc.u0Max24 lnGb lnClamp β₁ &&
  checkU0MaxTail s β₁ pbCap lllNat slackNat sc.u0Max24 lnGb lnClamp isFullSD (Nat.add β₁ 1) sc.tail

private noncomputable def clampShiftAt (lnClamp : Nat → Nat) (u : Nat → ℝ) (m : Nat) : ℝ :=
  ((m * lnClamp m : Nat) : ℝ) / (16777216 * (m : ℝ)) + (∑ j ∈ Finset.Ico 0 m, u j) / (m : ℝ)

private noncomputable def minShiftAux (lnClamp : Nat → Nat) (u : Nat → ℝ) : Nat → ℝ
  | 0 => u 0 + (20000 : ℝ) / 16777216
  | 1 => u 0 + (20000 : ℝ) / 16777216
  | m + 2 => min (minShiftAux lnClamp u (m + 1)) (clampShiftAt lnClamp u (m + 2))

private lemma minShiftAux_props {s : Nat} {lnClamp : Nat → Nat} {u : Nat → ℝ}
    (hu0 : -u 0 ≤ (20000 : ℝ) / 16777216)
    (hcl : ∀ m, 2 ≤ m → m ≤ s → -(∑ j ∈ Finset.Ico 0 m, u j) ≤ ((m * lnClamp m : Nat) : ℝ) / 16777216) :
    ∀ n ≤ s,
      0 ≤ minShiftAux lnClamp u n ∧
      minShiftAux lnClamp u n ≤ u 0 + (20000 : ℝ) / 16777216 ∧
      (∀ m, 2 ≤ m → m ≤ n → minShiftAux lnClamp u n ≤ clampShiftAt lnClamp u m) ∧
      (minShiftAux lnClamp u n = u 0 + (20000 : ℝ) / 16777216 ∨
        ∃ m, 2 ≤ m ∧ m ≤ n ∧ minShiftAux lnClamp u n = clampShiftAt lnClamp u m)
  | 0, _ => ⟨by simp [minShiftAux]; linarith, le_rfl, fun _ hm2 hm0 => by omega, Or.inl rfl⟩
  | 1, _ => ⟨by simp [minShiftAux]; linarith, le_rfl, fun _ hm2 hm1 => by omega, Or.inl rfl⟩
  | k + 2, hk => by
      have ih := minShiftAux_props hu0 hcl (k + 1) (by omega)
      have hc_nn : 0 ≤ clampShiftAt lnClamp u (k + 2) := by
        unfold clampShiftAt
        have hm_pos : (0 : ℝ) < ((k + 2 : Nat) : ℝ) := by positivity
        have h1 := hcl (k + 2) (by omega) hk
        have h2 : (((k + 2) * lnClamp (k + 2) : Nat) : ℝ) / (16777216 * ((k + 2 : Nat) : ℝ)) +
            (∑ j ∈ Finset.Ico 0 (k + 2), u j) / ((k + 2 : Nat) : ℝ) =
            ((((k + 2) * lnClamp (k + 2) : Nat) : ℝ) / 16777216 + ∑ j ∈ Finset.Ico 0 (k + 2), u j) /
              ((k + 2 : Nat) : ℝ) := by field_simp [hm_pos.ne']
        rw [h2]; exact div_nonneg (by linarith) hm_pos.le
      refine ⟨le_min ih.1 hc_nn, (min_le_left _ _).trans ih.2.1, fun m hm2 hmk => ?_, ?_⟩
      · by_cases he : m = k + 2
        · subst he; exact min_le_right _ _
        · exact (min_le_left _ _).trans (ih.2.2.1 m hm2 (by omega))
      · rcases min_choice (minShiftAux lnClamp u (k + 1)) (clampShiftAt lnClamp u (k + 2)) with hL | hR
        · rcases ih.2.2.2 with h0 | ⟨m, hm2, hmk, hm_eq⟩
          · exact Or.inl (by unfold minShiftAux; rw [hL, h0])
          · exact Or.inr ⟨m, hm2, by omega, by unfold minShiftAux; rw [hL, hm_eq]⟩
        · exact Or.inr ⟨k + 2, by omega, le_rfl, by unfold minShiftAux; exact hR⟩

private lemma e4LinVal_zero (s : Nat) (u : Nat → ℝ) : e4LinVal s .zero u = 0 := by
  unfold e4LinVal e4Pt e4Df
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [e4Sem_zero]

theorem shiftReduce_sound {s β₁ pbCap lllNat slackNat : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD : Bool} {u : Nat → ℝ}
    (hprof : PolyProfile s β₁ pbCap lllNat slackNat 83886080 lnGb lnClamp isFullSD u)
    {sc : ShiftReduceCert}
    (hchk : checkShiftReduceCert s β₁ pbCap lllNat slackNat lnGb lnClamp isFullSD sc = true) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧
      PolyProfile s β₁ pbCap lllNat slackNat sc.u0Max24 lnGb lnClamp isFullSD (fun j => u j - Δ) := by
  unfold checkShiftReduceCert at hchk
  simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, _⟩, hlen_b⟩, hsmall_b⟩, htail_b⟩
  have hlen : sc.tail.length = s - β₁ := Nat.eq_of_beq_eq_true hlen_b
  have hs1 : 1 ≤ s := by have := hprof.hβ; have := hprof.hs_lo; omega
  set Δ : ℝ := minShiftAux lnClamp u s
  have hms := minShiftAux_props hprof.hu0_lo hprof.hcl s le_rfl
  set u' : Nat → ℝ := fun j => u j - Δ
  have hshift_primal : ∀ a L,
      ((L - 1 : Nat) : ℝ) * u' a - (∑ j ∈ Finset.Ico (a + 1) (a + L), u' j) =
      ((L - 1 : Nat) : ℝ) * u a - (∑ j ∈ Finset.Ico (a + 1) (a + L), u j) := fun a L => by
    dsimp only [u']
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, show a + L - (a + 1) = L - 1 by omega, nsmul_eq_mul]; ring
  have hshift_dual : ∀ ap i, ap < i →
      (∑ j ∈ Finset.Ico ap i, u' j) - ((i + 1 - ap - 1 : Nat) : ℝ) * u' i =
      (∑ j ∈ Finset.Ico ap i, u j) - ((i + 1 - ap - 1 : Nat) : ℝ) * u i := fun ap i hapi => by
    dsimp only [u']
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, show i + 1 - ap - 1 = i - ap by omega, nsmul_eq_mul]; ring
  have hprof_u'_83 : PolyProfile s β₁ pbCap lllNat slackNat 83886080 lnGb lnClamp isFullSD u' := {
    hβ := hprof.hβ, hpb_lo := hprof.hpb_lo, hpb_hi := hprof.hpb_hi,
    hs_lo := hprof.hs_lo, hs_hi := hprof.hs_hi, hs255 := hprof.hs255,
    hu0_lo := by dsimp [u']; linarith [hms.2.1],
    hu0_hi := by dsimp [u']; linarith [hms.1, hprof.hu0_hi],
    hlll := fun j hj => by dsimp [u']; linarith [hprof.hlll j hj],
    htrim := by dsimp [u']; linarith [hprof.htrim],
    hprimal := fun a L hc => by rw [hshift_primal]; exact hprof.hprimal a L hc,
    hdual := fun ap i hc => by
      dsimp only []
      have hapi : ap < i := by
        cases isFullSD <;> simp only [↓reduceIte, Bool.false_eq_true] at hc
        · rcases hc with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
        · exact hc.1
      rw [hshift_dual ap i hapi]; exact hprof.hdual ap i hc,
    hcl := fun m hm2 hms_le => by
      have hle := hms.2.2.1 m hm2 hms_le
      unfold clampShiftAt at hle
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      dsimp only [u']
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hle hm_pos.le
      have hsimp : (m : ℝ) * (((m * lnClamp m : Nat) : ℝ) / (16777216 * (m : ℝ)) +
          (∑ j ∈ Finset.Ico 0 m, u j) / (m : ℝ)) =
          ((m * lnClamp m : Nat) : ℝ) / 16777216 + ∑ j ∈ Finset.Ico 0 m, u j := by
        field_simp [hm_pos.ne']
      linarith
  }
  have hu0'_hi : u' 0 ≤ (sc.u0Max24 : ℝ) / 16777216 := by
    rcases hms.2.2.2 with h0 | ⟨m, hm2, hms_le, hm_eq⟩
    · have : u' 0 = -(20000 : ℝ) / 16777216 := by dsimp [u', Δ]; linarith
      have hnn : (0 : ℝ) ≤ (sc.u0Max24 : ℝ) / 16777216 := by positivity
      linarith
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hsum_eq : ∑ j ∈ Finset.Ico 0 m, u' j = -((m * lnClamp m : Nat) : ℝ) / 16777216 := by
        have h1 : Δ = ((m * lnClamp m : Nat) : ℝ) / (16777216 * (m : ℝ)) + (∑ j ∈ Finset.Ico 0 m, u j) / (m : ℝ) := hm_eq
        dsimp only [u']
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
        have hmul : (m : ℝ) * Δ = ((m * lnClamp m : Nat) : ℝ) / 16777216 + ∑ j ∈ Finset.Ico 0 m, u j := by
          rw [h1]; field_simp [hm_pos.ne']
        linarith
      have hIco0 : ∑ j ∈ Finset.Ico 0 m, u' j = u' 0 + ∑ j ∈ Finset.Ico 1 m, u' j := by
        rw [← Finset.sum_Ico_consecutive u' (by omega : 0 ≤ 1) (by omega : 1 ≤ m)]; simp
      by_cases hmβ : m ≤ β₁
      · have hsm := checkU0MaxSmall_sound β₁ hsmall_b m hm2 hmβ
        have hp0 := hprof_u'_83.hprimal 0 m (by
          cases isFullSD
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl ⟨trivial, hm2, hmβ⟩
          · simp only [↓reduceIte]; exact ⟨by omega, hm2, hmβ, by omega⟩)
        have hsmR : (lnGb m : ℝ) + (slackNat : ℝ) ≤ (sc.u0Max24 : ℝ) + (lnClamp m : ℝ) := by exact_mod_cast hsm
        have hcomb : (m : ℝ) * u' 0 ≤ (m : ℝ) * ((sc.u0Max24 : ℝ) / 16777216) := by
          have hm1 : ((m - 1 : Nat) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          simp only [Nat.zero_add] at hp0; rw [hm1] at hp0
          push_cast at hp0 hsum_eq ⊢
          have := mul_le_mul_of_nonneg_left hsmR hm_pos.le
          linarith
        exact le_of_mul_le_mul_left hcomb hm_pos
      · have hidx : m - (β₁ + 1) < sc.tail.length := by omega
        have hone := checkU0MaxTail_get (β₁ + 1) sc.tail htail_b (m - (β₁ + 1)) hidx
        rw [show β₁ + 1 + (m - (β₁ + 1)) = m by omega] at hone
        unfold checkU0MaxOne at hone
        simp only [Bool.and_eq_true] at hone
        rcases hone with ⟨hd_b, hfold_b⟩
        have hdU0 : 0 < sc.tail[m - (β₁ + 1)].dU0 := Nat.le_of_ble_eq_true hd_b
        set cert := sc.tail[m - (β₁ + 1)]
        set t0 := e4Add4 .zero 0 0 (Nat.mul cert.dU0 (Nat.sub m 1)) 0 0
        set t1 := e4Add4 (e4Add4 t0 1 0 0 cert.dU0 0) m 0 0 0 cert.dU0
        cases hf : foldInlineNonneg s β₁ pbCap lllNat slackNat 83886080 lnGb lnClamp isFullSD true [] cert.lam t1 0 0 with
        | none => rw [hf] at hfold_b; simp at hfold_b
        | some res =>
          rw [hf] at hfold_b; rcases res with ⟨tF, dotP, dotM⟩; dsimp only [] at hfold_b
          cases hsw : sweepE4 s lllNat tF with
          | none => rw [hsw] at hfold_b; simp at hfold_b
          | some lllDot =>
            rw [hsw] at hfold_b; dsimp only [] at hfold_b
            have hble := Nat.le_of_ble_eq_true hfold_b
            obtain ⟨hw0, hval0⟩ := e4LinVal_addPt hprof.hs255 (t := .zero) trivial u' (idx := 0) (by omega) 0 (cert.dU0 * (m - 1))
            obtain ⟨hw1, hval1⟩ := e4LinVal_addDfRange hprof.hs255 hw0 u' (lo := 1) (hi := m) (by omega) hms_le cert.dU0 0
            obtain ⟨hwF, hlin⟩ := foldInlineNonneg_sound hprof_u'_83 (show CutsHold s u' [] from trivial)
              cert.lam t1 tF 0 dotP 0 dotM hw1 hf
            have hsw_le := sweepE4_sound hs1 hprof.hs255 hwF hprof_u'_83.hlll hsw
            have ht1_eq : e4LinVal s t1 u' = -(cert.dU0 : ℝ) * (((m - 1 : Nat) : ℝ) * u' 0 - ∑ j ∈ Finset.Ico 1 m, u' j) := by
              dsimp only [t1, t0]; simp only [nat_mul_eq, nat_sub_eq]
              rw [hval1, hval0, e4LinVal_zero]; push_cast; ring
            have hbleR : (dotP : ℝ) + (lllDot : ℝ) ≤ (dotM : ℝ) + (cert.dU0 : ℝ) * (m : ℝ) * ((sc.u0Max24 : ℝ) + (lnClamp m : ℝ)) := by
              have h1 : ((dotP + lllDot : Nat) : ℝ) ≤ ((dotM + cert.dU0 * m * (sc.u0Max24 + lnClamp m) : Nat) : ℝ) := by exact_mod_cast hble
              push_cast at h1; exact h1
            have hdU0_pos : (0 : ℝ) < (cert.dU0 : ℝ) := Nat.cast_pos.mpr hdU0
            have hm1 : ((m - 1 : Nat) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
            rw [hm1] at ht1_eq
            have hcomb : ((cert.dU0 : ℝ) * (m : ℝ)) * u' 0 ≤ ((cert.dU0 : ℝ) * (m : ℝ)) * ((sc.u0Max24 : ℝ) / 16777216) := by
              have hsum_d := congrArg (fun x => (cert.dU0 : ℝ) * x) hsum_eq
              have hIco_d := congrArg (fun x => (cert.dU0 : ℝ) * x) hIco0
              push_cast at hsum_d hIco_d hlin hsw_le ht1_eq hbleR ⊢
              linarith only [hbleR, hsum_d, hIco_d, hlin, hsw_le, ht1_eq]
            exact le_of_mul_le_mul_left hcomb (mul_pos hdU0_pos hm_pos)
  exact ⟨Δ, hms.1, { hprof_u'_83 with hu0_hi := hu0'_hi }⟩

/-! ## Section 5: Discovery #2 — Pure-`Nat` Box Witnesses (incl. `.prevLLL`), Smooth `Fenchel-ADR v3` & Hybrid Tree -/

/-- Coordinate box bound witness (`O(1)` `.root`, `.cutLLL`, `.lllTrim`, `.lllClamp`, `.prevLLL` + sparse `.poly`). -/
inductive ADRBoxWitness where
  | root
  | cutLLL (idx : Nat)
  | lllTrim
  | lllClamp
  | prevLLL
  | poly (dBox : Nat) (lam : List (PolyRow × Nat))

/-- Per-coordinate certificate for `j ∈ {1, ..., s - 1}` (pure-`Nat` `lamPos`/`lamNeg`, ZERO `Int`!). -/
structure FenchelCoordCert where
  loShift   : Nat
  hiShift   : Nat
  loW       : ADRBoxWitness
  hiW       : ADRBoxWitness
  wAdr      : Nat
  fLo24     : Nat
  fHi24     : Nat
  certLo    : ThetaEndCert
  certHi    : ThetaEndCert
  slopeNum  : Nat
  bShiftNum : Nat
  a24       : Nat
  b24       : Nat
  certA     : ThetaDerivLoCert
  certB     : ThetaDerivHiCert
  zShift    : Nat
  fZ24      : Nat
  certZ     : ThetaEndCert
  lamPos    : List (Nat × Nat)
  lamNeg    : List (Nat × Nat)

structure FenchelADRLeafCert where
  c       : Nat
  dAdr    : Nat
  xNum24  : Nat
  nodeUB  : Nat
  rows    : List PolyRow
  coords  : List FenchelCoordCert
  lam0Pos : List (Nat × Nat)
  lam0Neg : List (Nat × Nat)

inductive FenchelADRTree where
  | leaf (cert : FenchelADRLeafCert)
  | split (j cutNat : Nat) (leTree geTree : FenchelADRTree)

structure FenchelADRRootBound where
  loShift : Nat
  hiShift : Nat
  loW     : ADRBoxWitness
  hiW     : ADRBoxWitness

structure FenchelADRBundle where
  shift   : ShiftReduceCert
  rootBox : List FenchelADRRootBound
  tree    : FenchelADRTree

def checkADRBoxLo (s β₁ pbCap lllNat slackNat u0Max24 j loShift rootLo prevLo : Nat)
    (lnGb lnClamp : Nat → Nat) (isFullSD : Bool) (cuts : List (Nat × Bool × Nat)) :
    ADRBoxWitness → Bool
  | .root => Nat.ble loShift rootLo
  | .prevLLL => Nat.blt 0 prevLo && Nat.ble (Nat.add loShift lllNat) prevLo
  | .cutLLL idx =>
      match listGetCut idx cuts with
      | some (i, false, cutNat) =>
          Nat.ble i j && Nat.ble (Nat.add loShift (Nat.mul (Nat.sub j i) lllNat)) cutNat
      | _ => false
  | .lllClamp =>
      Nat.ble loShift CUT_SHIFT &&
      Nat.ble (Nat.add (Nat.mul 2 (lnClamp (Nat.add j 1))) (Nat.mul j lllNat))
        (Nat.mul 2 (Nat.sub CUT_SHIFT loShift))
  | .poly dBox lam =>
      Nat.blt 0 dBox &&
      let tInit := e4Add4 .zero j dBox 0 0 0
      match foldInlineNonneg s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD false cuts lam tInit 0 0 with
      | some (tF, dotP, dotM) =>
          match sweepE4 s lllNat tF with
          | some lllDot =>
              Nat.ble (Nat.add (Nat.add dotP lllDot) (Nat.mul dBox loShift))
                (Nat.add dotM (Nat.mul dBox CUT_SHIFT))
          | none => false
      | none => false
  | .lllTrim => false

def checkADRBoxHi (s β₁ pbCap lllNat slackNat u0Max24 j hiShift rootHi : Nat)
    (lnGb lnClamp : Nat → Nat) (isFullSD : Bool) (cuts : List (Nat × Bool × Nat)) :
    ADRBoxWitness → Bool
  | .root => Nat.ble rootHi hiShift
  | .cutLLL idx =>
      match listGetCut idx cuts with
      | some (i, true, cutNat) =>
          Nat.ble j i && Nat.ble (Nat.add cutNat (Nat.mul (Nat.sub i j) lllNat)) hiShift
      | _ => false
  | .lllTrim =>
      Nat.ble (Nat.add CUT_SHIFT (Nat.add u0Max24 (Nat.mul (Nat.sub (Nat.sub s 1) j) lllNat))) hiShift
  | .poly dBox lam =>
      Nat.blt 0 dBox &&
      let tInit := e4Add4 .zero j 0 dBox 0 0
      match foldInlineNonneg s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD false cuts lam tInit 0 0 with
      | some (tF, dotP, dotM) =>
          match sweepE4 s lllNat tF with
          | some lllDot =>
              Nat.ble (Nat.add (Nat.add dotP lllDot) (Nat.mul dBox CUT_SHIFT))
                (Nat.add dotM (Nat.mul dBox hiShift))
          | none => false
      | none => false
  | .lllClamp => false
  | .prevLLL => false

def isNonRootWitness : ADRBoxWitness → Bool
  | .root => false
  | _ => true

def checkADRRootBoxList (s β₁ pbCap lllNat slackNat u0Max24 : Nat) (lnGb lnClamp : Nat → Nat)
    (isFullSD : Bool) : Nat → Nat → List FenchelADRRootBound → Bool
  | _, _, [] => true
  | j, prevLo, rb :: rest =>
      Nat.ble 376000000 rb.loShift &&
      Nat.ble rb.loShift rb.hiShift &&
      isNonRootWitness rb.loW && isNonRootWitness rb.hiW &&
      checkADRBoxLo s β₁ pbCap lllNat slackNat u0Max24 j rb.loShift 0 prevLo lnGb lnClamp isFullSD [] rb.loW &&
      checkADRBoxHi s β₁ pbCap lllNat slackNat u0Max24 j rb.hiShift 0 lnGb lnClamp isFullSD [] rb.hiW &&
      checkADRRootBoxList s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD (Nat.add j 1) rb.loShift rest

/-- Process all coordinates `j = 1 .. s - 1` using `O(nnz)` `E4Tree` + `M5Tree` + `Δ²` `mgnLll`. -/
def checkFenchelCoords (s β₁ pbCap lllNat slackNat u0Max24 c dAdr : Nat) (lnGb lnClamp : Nat → Nat)
    (isFullSD : Bool) (cuts : List (Nat × Bool × Nat)) (rt : Row4Tree) :
    Nat → List FenchelADRRootBound → List FenchelCoordCert →
    E4Tree → Nat → Nat → Nat → M5Tree → E4Tree →
    Option (E4Tree × Nat × Nat × Nat × M5Tree × E4Tree)
  | _, [], [], slTree, sumSl, sumB, sumFZ, mgn, mgnLll => some (slTree, sumSl, sumB, sumFZ, mgn, mgnLll)
  | j, rb :: rbRest, cc :: ccRest, slTree, sumSl, sumB, sumFZ, mgn, mgnLll =>
      let boxOk :=
        Nat.ble cc.loShift cc.hiShift &&
        Nat.ble cc.wAdr dAdr &&
        checkADRBoxLo s β₁ pbCap lllNat slackNat u0Max24 j cc.loShift rb.loShift 0 lnGb lnClamp isFullSD cuts cc.loW &&
        checkADRBoxHi s β₁ pbCap lllNat slackNat u0Max24 j cc.hiShift rb.hiShift lnGb lnClamp isFullSD cuts cc.hiW
      match boxOk with
      | false => none
      | true =>
          let wSec := Nat.sub dAdr cc.wAdr
          let secOk :=
            match Nat.beq wSec 0 with
            | true => Nat.beq cc.slopeNum 0 && Nat.beq cc.bShiftNum 0
            | false =>
                checkThetaEndNat c cc.loShift cc.fLo24 cc.certLo &&
                checkThetaEndNat c cc.hiShift cc.fHi24 cc.certHi &&
                Nat.ble (Nat.add (Nat.mul wSec cc.fLo24) (Nat.mul cc.slopeNum cc.loShift)) cc.bShiftNum &&
                Nat.ble (Nat.add (Nat.mul wSec cc.fHi24) (Nat.mul cc.slopeNum cc.hiShift)) cc.bShiftNum
          match secOk with
          | false => none
          | true =>
              let slTree' := match Nat.beq cc.slopeNum 0 with | true => slTree | false => e4Add4 slTree j cc.slopeNum 0 0 0
              let sumSl' := Nat.add sumSl cc.slopeNum
              let sumB' := Nat.add sumB cc.bShiftNum
              match Nat.beq cc.wAdr 0 with
              | true =>
                  checkFenchelCoords s β₁ pbCap lllNat slackNat u0Max24 c dAdr lnGb lnClamp isFullSD cuts rt
                    (Nat.add j 1) rbRest ccRest slTree' sumSl' sumB' sumFZ mgn mgnLll
              | false =>
                  let derivOk :=
                    Nat.ble cc.a24 cc.b24 && Nat.ble cc.b24 8388608 &&
                    checkThetaDerivLoNat c cc.hiShift cc.a24 cc.certA &&
                    checkThetaDerivHiNat c cc.loShift cc.b24 cc.certB &&
                    checkThetaEndNat c cc.zShift cc.fZ24 cc.certZ
                  match derivOk with
                  | false => none
                  | true =>
                      let tInit := e4Add4 .zero j cc.wAdr 0 0 0
                      match foldLamPos s cuts rt cc.a24 cc.lamPos tInit 0 0 mgn with
                      | none => none
                      | some (acc1, dotP1, dotM1, mgn1) =>
                          match foldLamNeg s cuts rt cc.b24 cc.lamNeg acc1 dotP1 dotM1 mgn1 with
                          | none => none
                          | some (tJ, dotP2, dotM2, mgn2) =>
                              match sweepE4ADR s lllNat cc.a24 cc.b24 tJ dotP2 dotM2 mgnLll with
                              | none => none
                              | some (dotPF, dotMF, mgnLll') =>
                                  match Nat.ble (Nat.add (Nat.mul cc.wAdr cc.zShift) dotPF)
                                          (Nat.add (Nat.mul cc.wAdr CUT_SHIFT) dotMF) with
                                  | false => none
                                  | true =>
                                      let sumFZ' := Nat.add sumFZ (Nat.mul cc.wAdr cc.fZ24)
                                      checkFenchelCoords s β₁ pbCap lllNat slackNat u0Max24 c dAdr lnGb lnClamp isFullSD cuts rt
                                        (Nat.add j 1) rbRest ccRest slTree' sumSl' sumB' sumFZ' mgn2 mgnLll'
  | _, _, _, _, _, _, _, _, _ => none

def checkFenchelADRLeaf (s β₁ pbCap lllNat slackNat u0Max24 nodeCap : Nat)
    (lnGb lnClamp : Nat → Nat) (isFullSD : Bool) (rootBox : List FenchelADRRootBound)
    (cuts : List (Nat × Bool × Nat)) (cert : FenchelADRLeafCert) : Bool :=
  Nat.ble 1 s && Nat.ble s 255 &&
  Nat.ble 1 cert.c && Nat.ble cert.c 50 &&
  Nat.blt 0 cert.dAdr &&
  Nat.ble cert.nodeUB nodeCap &&
  Nat.beq cert.coords.length (Nat.sub s 1) &&
  Nat.ble (Nat.mul (Nat.add cert.c 6) 16777216) cert.xNum24 &&
  match buildRow5Tree s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD cuts 0 cert.rows .empty with
  | none => false
  | some rt =>
      match checkFenchelCoords s β₁ pbCap lllNat slackNat u0Max24 cert.c cert.dAdr lnGb lnClamp isFullSD cuts rt
              1 rootBox cert.coords .zero 0 0 0 .zero .zero with
      | none => false
      | some (slTree, sumSl, sumB, sumFZ, mgn1, mgnLll) =>
          match foldLamPos s cuts rt 16777216 cert.lam0Pos slTree 0 0 mgn1 with
          | none => false
          | some (acc01, dot0P1, dot0M1, mgn2) =>
              match foldLamNeg s cuts rt 16777216 cert.lam0Neg acc01 dot0P1 dot0M1 mgn2 with
              | none => false
              | some (t0, dot0P2, dot0M2, mgnFinal) =>
                  match sweepE4Lam0 s lllNat t0 mgnLll dot0P2 dot0M2 with
                  | none => false
                  | some (dot0PF, dot0MF) =>
                      m5AllGe5 mgnFinal &&
                      Nat.ble
                        (Nat.add (Nat.add (Nat.mul (Nat.mul cert.dAdr cert.c) 16777216) sumB) (Nat.add sumFZ dot0PF))
                        (Nat.add (Nat.add (Nat.mul cert.dAdr cert.xNum24) (Nat.mul sumSl CUT_SHIFT)) dot0MF) &&
                      expMulCheckNat (Nat.add s 1) cert.xNum24 16777216 (Nat.mul 2 cert.nodeUB) 1

def checkFenchelADRTree (s β₁ pbCap lllNat slackNat u0Max24 nodeCap : Nat)
    (lnGb lnClamp : Nat → Nat) (isFullSD : Bool) (rootBox : List FenchelADRRootBound)
    (cuts : List (Nat × Bool × Nat)) : FenchelADRTree → Bool
  | .leaf cert =>
      checkFenchelADRLeaf s β₁ pbCap lllNat slackNat u0Max24 nodeCap lnGb lnClamp isFullSD rootBox cuts cert
  | .split j cutNat leT geT =>
      Nat.ble 1 j && Nat.blt j s &&
      checkFenchelADRTree s β₁ pbCap lllNat slackNat u0Max24 nodeCap lnGb lnClamp isFullSD rootBox
        ((j, true, cutNat) :: cuts) leT &&
      checkFenchelADRTree s β₁ pbCap lllNat slackNat u0Max24 nodeCap lnGb lnClamp isFullSD rootBox
        ((j, false, cutNat) :: cuts) geT

def checkFenchelADRBundle (s β₁ pbCap lllNat slackNat nodeCap : Nat)
    (lnGb lnClamp : Nat → Nat) (isFullSD : Bool) (b : FenchelADRBundle) : Bool :=
  Nat.ble 1 s && Nat.ble s 255 &&
  Nat.beq b.rootBox.length (Nat.sub s 1) &&
  checkShiftReduceCert s β₁ pbCap lllNat slackNat lnGb lnClamp isFullSD b.shift &&
  checkADRRootBoxList s β₁ pbCap lllNat slackNat b.shift.u0Max24 lnGb lnClamp isFullSD 1 0 b.rootBox &&
  checkFenchelADRTree s β₁ pbCap lllNat slackNat b.shift.u0Max24 nodeCap lnGb lnClamp isFullSD
    b.rootBox [] b.tree

/-! ## Section 6: Master Soundness Proof (`fenchelADRBundle_sound`) -/

private lemma exp_mul_chernoffSR_le_half_succ_255 {s : Nat} {c x : ℝ} {fZ : Nat → ℝ}
    (hs1 : 1 ≤ s) (hs255 : s ≤ 255) (hcx : c + 6 ≤ x)
    (hf : ∀ j, 1 ≤ fZ j)
    (hprod : Real.exp c * ∏ j ∈ Finset.Ico 1 s, fZ j ≤ Real.exp x) :
    Real.exp c * chernoffSR fZ (fun j => (fZ j - 1) / 2) (s - 1) ≤
      (((s + 1 : Nat) : ℝ) / 2) * Real.exp x := by
  rw [chernoffSR_eq_half_H]
  have hs_sub : s - 1 + 1 = s := by omega
  have hH := chernoffHR_le_mul_prod fZ hf (s - 1)
  rw [hs_sub] at hH
  have hcast_s : 1 + ((s - 1 : Nat) : ℝ) = (s : ℝ) := by
    have : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs1]; simp
    linarith
  rw [hcast_s]
  have hexp_pos : 0 ≤ Real.exp c := (Real.exp_pos c).le
  have hexp6 : (255 : ℝ) ≤ Real.exp 6 := by
    have he1 : (26 : ℝ) / 10 ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hpow := pow_le_pow_left₀ (by norm_num) he1 6
    rw [← Real.exp_nat_mul] at hpow
    simp only [Nat.cast_ofNat, mul_one] at hpow
    exact (by norm_num : (255 : ℝ) ≤ ((26 : ℝ) / 10) ^ 6).trans hpow
  have hs_exp : (s : ℝ) * Real.exp c ≤ Real.exp x := by
    have hsR : (s : ℝ) ≤ 255 := by exact_mod_cast hs255
    calc (s : ℝ) * Real.exp c ≤ 255 * Real.exp c := mul_le_mul_of_nonneg_right hsR hexp_pos
      _ ≤ Real.exp 6 * Real.exp c := mul_le_mul_of_nonneg_right hexp6 hexp_pos
      _ = Real.exp (c + 6) := by rw [← Real.exp_add, add_comm]
      _ ≤ Real.exp x := Real.exp_le_exp.mpr hcx
  have h1 : Real.exp c * (((s : ℝ) + chernoffHR fZ s) / 2) ≤
      ((s : ℝ) * Real.exp c + (s : ℝ) * (Real.exp c * ∏ j ∈ Finset.Ico 1 s, fZ j)) / 2 := by
    have hm := mul_le_mul_of_nonneg_left (show (s : ℝ) + chernoffHR fZ s ≤ (s : ℝ) + (s : ℝ) * ∏ j ∈ Finset.Ico 1 s, fZ j by linarith) hexp_pos
    linarith
  have h2 : (s : ℝ) * (Real.exp c * ∏ j ∈ Finset.Ico 1 s, fZ j) ≤ (s : ℝ) * Real.exp x :=
    mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg s)
  rw [hs_sub]; push_cast; linarith

private theorem lll_tele_adr {s lllNat : Nat} {u : Nat → ℝ}
    (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216) :
    ∀ (k a : Nat), a + k < s → u a - u (a + k) ≤ ((k : Nat) : ℝ) * (lllNat : ℝ) / 16777216
  | 0, _, _ => by simp
  | k + 1, a, h => by
      have ih := lll_tele_adr hlll k a (by omega)
      have hstep := hlll (a + k) (by omega)
      rw [show a + (k + 1) = (a + k) + 1 by omega]; push_cast; linarith

private lemma sum_sub_range_le_tri {j : Nat} :
    (∑ t ∈ Finset.range (j + 1), ((j - t : Nat) : ℝ)) = ((j : ℝ) * ((j : ℝ) + 1)) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ t ∈ Finset.range (j + 1), ((j + 1 - t : Nat) : ℝ) =
        ∑ t ∈ Finset.range (j + 1), (((j - t : Nat) : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t ≤ j := by have := Finset.mem_range.mp ht; omega
      have : j + 1 - t = (j - t) + 1 := by omega
      rw [this]; push_cast; ring
    rw [hshift, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp; push_cast; ring

private theorem checkADRBoxLo_sound {s β₁ pbCap lllNat slackNat u0Max24 j loShift rootLo prevLo : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD : Bool} {cuts : List (Nat × Bool × Nat)} {u : Nat → ℝ}
    (hprof : PolyProfile s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD u)
    (hcuts : CutsHold s u cuts) (hj1 : 1 ≤ j) (hjs : j < s)
    (hroot : rootLo = 0 ∨ ((rootLo : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u j)
    (hprev : prevLo = 0 ∨ (2 ≤ j ∧ ((prevLo : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u (j - 1)))
    (w : ADRBoxWitness)
    (hchk : checkADRBoxLo s β₁ pbCap lllNat slackNat u0Max24 j loShift rootLo prevLo lnGb lnClamp isFullSD cuts w = true)
    (hnotRoot0 : w = .root → rootLo ≠ 0) :
    ((loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u j := by
  have hs1 : 1 ≤ s := by omega
  cases w with
  | root =>
    dsimp only [checkADRBoxLo] at hchk
    have hr := hroot.resolve_left (hnotRoot0 rfl)
    have hle : (loShift : ℝ) ≤ (rootLo : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hchk
    linarith
  | prevLLL =>
    dsimp only [checkADRBoxLo] at hchk
    simp only [Bool.and_eq_true, nat_add_eq] at hchk
    have hp0 : 0 < prevLo := Nat.le_of_ble_eq_true hchk.1
    have hle : (loShift : ℝ) + (lllNat : ℝ) ≤ (prevLo : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hchk.2
    obtain ⟨hj2, hpu⟩ := hprev.resolve_left (by omega)
    have hstep := hprof.hlll (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hstep
    linarith
  | cutLLL idx =>
    dsimp only [checkADRBoxLo] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUp, cutNat⟩
      cases isUp with
      | true => rw [hget] at hchk; simp at hchk
      | false =>
        rw [hget] at hchk; simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
        have hij : i ≤ j := Nat.le_of_ble_eq_true hchk.1
        have hleR : (loShift : ℝ) + ((j - i : Nat) : ℝ) * (lllNat : ℝ) ≤ (cutNat : ℝ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hchk.2
        have hc := cutsHold_get_adr cuts idx (i, false, cutNat) hcuts hget
        simp only [Bool.false_eq_true, ↓reduceIte] at hc
        have htele := lll_tele_adr hprof.hlll (j - i) i (by omega)
        rw [show i + (j - i) = j by omega] at htele
        linarith [hc.2.2]
  | lllClamp =>
    dsimp only [checkADRBoxLo] at hchk; simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
    have hleC : loShift ≤ CUT_SHIFT := Nat.le_of_ble_eq_true hchk.1
    have hbd : 2 * lnClamp (j + 1) + j * lllNat ≤ 2 * (CUT_SHIFT - loShift) := Nat.le_of_ble_eq_true hchk.2
    have hcl := hprof.hcl (j + 1) (by omega) (by omega)
    have htele_sum : ∑ t ∈ Finset.range (j + 1), (u t - u j) ≤
        ((j : ℝ) * ((j : ℝ) + 1) / 2) * ((lllNat : ℝ) / 16777216) := by
      have hpt : ∀ t ∈ Finset.range (j + 1), u t - u j ≤ ((j - t : Nat) : ℝ) * ((lllNat : ℝ) / 16777216) := fun t ht => by
        have ht' : t ≤ j := by have := Finset.mem_range.mp ht; omega
        have h := lll_tele_adr hprof.hlll (j - t) t (by omega)
        rw [show t + (j - t) = j by omega] at h; linarith
      calc ∑ t ∈ Finset.range (j + 1), (u t - u j)
          ≤ ∑ t ∈ Finset.range (j + 1), ((j - t : Nat) : ℝ) * ((lllNat : ℝ) / 16777216) := Finset.sum_le_sum hpt
        _ = (∑ t ∈ Finset.range (j + 1), ((j - t : Nat) : ℝ)) * ((lllNat : ℝ) / 16777216) := by rw [← Finset.sum_mul]
        _ = ((j : ℝ) * ((j : ℝ) + 1) / 2) * ((lllNat : ℝ) / 16777216) := by rw [sum_sub_range_le_tri]
    have hIco_eq : Finset.Ico 0 (j + 1) = Finset.range (j + 1) := by ext x; simp
    rw [hIco_eq] at hcl
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htele_sum
    have hj1P : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hbdR : 2 * (lnClamp (j + 1) : ℝ) + (j : ℝ) * (lllNat : ℝ) ≤ 2 * ((CUT_SHIFT : ℝ) - (loShift : ℝ)) := by
      have h1 : ((2 * lnClamp (j + 1) + j * lllNat : Nat) : ℝ) ≤ ((2 * (CUT_SHIFT - loShift) : Nat) : ℝ) := by exact_mod_cast hbd
      rw [Nat.cast_mul, Nat.cast_sub hleC] at h1; push_cast at h1; exact h1
    have hmul : ((j : ℝ) + 1) * (((loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) ≤ ((j : ℝ) + 1) * u j := by
      have hbd_mul := mul_le_mul_of_nonneg_left hbdR hj1P.le
      push_cast at hcl htele_sum hbd_mul ⊢
      linarith only [hcl, htele_sum, hbd_mul]
    exact le_of_mul_le_mul_left hmul hj1P
  | lllTrim => simp [checkADRBoxLo] at hchk
  | poly dBox lam =>
    dsimp only [checkADRBoxLo] at hchk; simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hd_b, hfold_b⟩
    have hdBox : 0 < dBox := Nat.le_of_ble_eq_true hd_b
    set tInit := e4Add4 .zero j dBox 0 0 0
    cases hf : foldInlineNonneg s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD false cuts lam tInit 0 0 with
    | none => rw [hf] at hfold_b; simp at hfold_b
    | some res =>
      rw [hf] at hfold_b; rcases res with ⟨tF, dotP, dotM⟩; dsimp only [] at hfold_b
      cases hsw : sweepE4 s lllNat tF with
      | none => rw [hsw] at hfold_b; simp at hfold_b
      | some lllDot =>
        rw [hsw] at hfold_b; dsimp only [] at hfold_b
        have hble := Nat.le_of_ble_eq_true hfold_b
        obtain ⟨hw0, hval0⟩ := e4LinVal_addPt hprof.hs255 (t := .zero) trivial u hjs dBox 0
        obtain ⟨hwF, hlin⟩ := foldInlineNonneg_sound hprof hcuts lam tInit tF 0 dotP 0 dotM hw0 hf
        have hsw_le := sweepE4_sound hs1 hprof.hs255 hwF hprof.hlll hsw
        rw [e4LinVal_zero] at hval0
        have hbleR : (dotP : ℝ) + (lllDot : ℝ) + (dBox : ℝ) * (loShift : ℝ) ≤ (dotM : ℝ) + (dBox : ℝ) * (CUT_SHIFT : ℝ) := by
          have h1 : ((dotP + lllDot + dBox * loShift : Nat) : ℝ) ≤ ((dotM + dBox * CUT_SHIFT : Nat) : ℝ) := by exact_mod_cast hble
          push_cast at h1; exact h1
        have hmul : (dBox : ℝ) * (((loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) ≤ (dBox : ℝ) * u j := by
          push_cast at hval0 hlin hsw_le ⊢; linarith
        exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr hdBox)

private theorem checkADRBoxHi_sound {s β₁ pbCap lllNat slackNat u0Max24 j hiShift rootHi : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD : Bool} {cuts : List (Nat × Bool × Nat)} {u : Nat → ℝ}
    (hprof : PolyProfile s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD u)
    (hcuts : CutsHold s u cuts) (hj1 : 1 ≤ j) (hjs : j < s)
    (hroot : rootHi = 0 ∨ u j ≤ ((rootHi : ℝ) - (CUT_SHIFT : ℝ)) / 16777216)
    (w : ADRBoxWitness)
    (hchk : checkADRBoxHi s β₁ pbCap lllNat slackNat u0Max24 j hiShift rootHi lnGb lnClamp isFullSD cuts w = true)
    (hnotRoot0 : w = .root → rootHi ≠ 0) :
    u j ≤ ((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
  have hs1 : 1 ≤ s := by omega
  cases w with
  | root =>
    dsimp only [checkADRBoxHi] at hchk
    have hr := hroot.resolve_left (hnotRoot0 rfl)
    have hle : (rootHi : ℝ) ≤ (hiShift : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hchk
    linarith
  | cutLLL idx =>
    dsimp only [checkADRBoxHi] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUp, cutNat⟩
      cases isUp with
      | false => rw [hget] at hchk; simp at hchk
      | true =>
        rw [hget] at hchk; simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
        have hji : j ≤ i := Nat.le_of_ble_eq_true hchk.1
        have hleR : (cutNat : ℝ) + ((i - j : Nat) : ℝ) * (lllNat : ℝ) ≤ (hiShift : ℝ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hchk.2
        have hc := cutsHold_get_adr cuts idx (i, true, cutNat) hcuts hget
        simp only [↓reduceIte] at hc
        have htele := lll_tele_adr hprof.hlll (i - j) j (by omega)
        rw [show j + (i - j) = i by omega] at htele
        linarith [hc.2.2]
  | lllTrim =>
    dsimp only [checkADRBoxHi] at hchk
    have hle : CUT_SHIFT + (u0Max24 + (s - 1 - j) * lllNat) ≤ hiShift := Nat.le_of_ble_eq_true hchk
    have hleR : (CUT_SHIFT : ℝ) + (u0Max24 : ℝ) + ((s - 1 - j : Nat) : ℝ) * (lllNat : ℝ) ≤ (hiShift : ℝ) := by
      have h1 : ((CUT_SHIFT + (u0Max24 + (s - 1 - j) * lllNat) : Nat) : ℝ) ≤ (hiShift : ℝ) := by exact_mod_cast hle
      push_cast at h1; linarith
    have htele := lll_tele_adr hprof.hlll (s - 1 - j) j (by omega)
    rw [show j + (s - 1 - j) = s - 1 by omega] at htele
    linarith [hprof.htrim, hprof.hu0_hi]
  | lllClamp => simp [checkADRBoxHi] at hchk
  | prevLLL => simp [checkADRBoxHi] at hchk
  | poly dBox lam =>
    dsimp only [checkADRBoxHi] at hchk; simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hd_b, hfold_b⟩
    have hdBox : 0 < dBox := Nat.le_of_ble_eq_true hd_b
    set tInit := e4Add4 .zero j 0 dBox 0 0
    cases hf : foldInlineNonneg s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD false cuts lam tInit 0 0 with
    | none => rw [hf] at hfold_b; simp at hfold_b
    | some res =>
      rw [hf] at hfold_b; rcases res with ⟨tF, dotP, dotM⟩; dsimp only [] at hfold_b
      cases hsw : sweepE4 s lllNat tF with
      | none => rw [hsw] at hfold_b; simp at hfold_b
      | some lllDot =>
        rw [hsw] at hfold_b; dsimp only [] at hfold_b
        have hble := Nat.le_of_ble_eq_true hfold_b
        obtain ⟨hw0, hval0⟩ := e4LinVal_addPt hprof.hs255 (t := .zero) trivial u hjs 0 dBox
        obtain ⟨hwF, hlin⟩ := foldInlineNonneg_sound hprof hcuts lam tInit tF 0 dotP 0 dotM hw0 hf
        have hsw_le := sweepE4_sound hs1 hprof.hs255 hwF hprof.hlll hsw
        rw [e4LinVal_zero] at hval0
        have hbleR : (dotP : ℝ) + (lllDot : ℝ) + (dBox : ℝ) * (CUT_SHIFT : ℝ) ≤ (dotM : ℝ) + (dBox : ℝ) * (hiShift : ℝ) := by
          have h1 : ((dotP + lllDot + dBox * CUT_SHIFT : Nat) : ℝ) ≤ ((dotM + dBox * hiShift : Nat) : ℝ) := by exact_mod_cast hble
          push_cast at h1; exact h1
        have hmul : (dBox : ℝ) * u j ≤ (dBox : ℝ) * (((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) := by
          push_cast at hval0 hlin hsw_le ⊢; linarith
        exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr hdBox)

private lemma checkADRRootBoxList_sound {s β₁ pbCap lllNat slackNat u0Max24 : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD : Bool} {u : Nat → ℝ}
    (hprof : PolyProfile s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD u) :
    ∀ (j0 prevLo : Nat) (rbs : List FenchelADRRootBound),
      1 ≤ j0 → j0 + rbs.length ≤ s →
      (prevLo = 0 ∨ (2 ≤ j0 ∧ ((prevLo : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u (j0 - 1))) →
      checkADRRootBoxList s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD j0 prevLo rbs = true →
      ∀ (k : Nat) (hk : k < rbs.length),
        376000000 ≤ rbs[k].loShift ∧
        ((rbs[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u (j0 + k) ∧
        u (j0 + k) ≤ ((rbs[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
  | _, _, [], _, _, _, _, _, hk => by simp at hk
  | j0, prevLo, rb :: rest, hj0, hlen, hprev, hchk, k, hk => by
      unfold checkADRRootBoxList at hchk; simp only [Bool.and_eq_true, nat_add_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨h376_b, _⟩, hnrLo⟩, hnrHi⟩, hlo_b⟩, hhi_b⟩, hrest_b⟩
      have h376 : 376000000 ≤ rb.loShift := Nat.le_of_ble_eq_true h376_b
      have hlo_ne : rb.loW = .root → (0 : Nat) ≠ 0 := fun h => by rw [h] at hnrLo; simp [isNonRootWitness] at hnrLo
      have hhi_ne : rb.hiW = .root → (0 : Nat) ≠ 0 := fun h => by rw [h] at hnrHi; simp [isNonRootWitness] at hnrHi
      have hlo_u : ((rb.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u j0 :=
        checkADRBoxLo_sound hprof (show CutsHold s u [] from trivial) hj0 (by simp at hlen; omega) (Or.inl rfl) hprev rb.loW hlo_b hlo_ne
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        exact ⟨h376, hlo_u,
          checkADRBoxHi_sound hprof (show CutsHold s u [] from trivial) hj0 (by simp at hlen; omega) (Or.inl rfl) rb.hiW hhi_b hhi_ne⟩
      | succ k' =>
        have ih := checkADRRootBoxList_sound hprof (j0 + 1) rb.loShift rest (by omega)
          (by simp at hlen; omega) (Or.inr ⟨by omega, by simpa using hlo_u⟩) hrest_b k' (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private theorem checkFenchelCoords_sound {s β₁ pbCap lllNat slackNat u0Max24 c dAdr : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD : Bool}
    {cuts : List (Nat × Bool × Nat)} {rt : Row4Tree} {u : Nat → ℝ}
    (hc : 0 < c) (hdAdr : 0 < dAdr)
    (hprof : PolyProfile s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD u)
    (hcuts : CutsHold s u cuts)
    (hrt : rt.AllValid (fun p => RowValidNat s cuts u p.1 p.2.1 p.2.2)) :
    ∀ (j0 : Nat) (rbs : List FenchelADRRootBound) (ccs : List FenchelCoordCert)
      (slT slT' : E4Tree) (sumSl sumSl' sumB sumB' sumFZ sumFZ' : Nat)
      (mgn mgn' : M5Tree) (mgnL mgnL' : E4Tree),
      1 ≤ j0 → j0 + ccs.length ≤ s → slT.WF 4 → mgn.WF 5 → mgnL.WF 4 →
      (∀ (k : Nat) (hk : k < rbs.length),
        376000000 ≤ rbs[k].loShift ∧
        ((rbs[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u (j0 + k) ∧
        u (j0 + k) ≤ ((rbs[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) →
      checkFenchelCoords s β₁ pbCap lllNat slackNat u0Max24 c dAdr lnGb lnClamp isFullSD cuts rt
        j0 rbs ccs slT sumSl sumB sumFZ mgn mgnL =
        some (slT', sumSl', sumB', sumFZ', mgn', mgnL') →
      slT'.WF 4 ∧ mgn'.WF 5 ∧ mgnL'.WF 4 ∧
      (dAdr : ℝ) * (∑ j ∈ Finset.Ico j0 (j0 + ccs.length), Real.log (theta3 ((c : ℝ) * Real.exp (u j)))) ≤
        (((sumB' : ℝ) - (sumB : ℝ)) - ((sumSl' : ℝ) - (sumSl : ℝ)) * (CUT_SHIFT : ℝ) +
          ((sumFZ' : ℝ) - (sumFZ : ℝ))) / 16777216 -
        (e4LinVal s slT' u - e4LinVal s slT u) -
        (∑ r ∈ Finset.range 1024, ((m5Val mgn' r - m5Val mgn r : Int) : ℝ) * rowSlackR s cuts rt u r) / 16777216 -
        (∑ k ∈ Finset.range (s - 1), ((mgnLVal mgnL' k - mgnLVal mgnL k : Int) : ℝ) * lllSlackR lllNat u k) / 16777216
  | j0, [], [], slT, slT', sumSl, sumSl', sumB, sumB', sumFZ, sumFZ', mgn, mgn', mgnL, mgnL',
      _, _, hwfS, hwfM, hwfL, _, hchk => by
      simp only [checkFenchelCoords, Option.some.injEq, Prod.mk.injEq] at hchk
      rcases hchk with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hwfS, hwfM, hwfL, by simp⟩
  | _, [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk => by simp [checkFenchelCoords] at hchk
  | _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk => by simp [checkFenchelCoords] at hchk
  | j0, rb :: rbRest, cc :: ccRest, slT, slT', sumSl, sumSl', sumB, sumB', sumFZ, sumFZ',
      mgn, mgn', mgnL, mgnL', hj0, hlen, hwfS, hwfM, hwfL, hroot, hchk => by
      have hj0s : j0 < s := by simp at hlen; omega
      have hs1 : 1 ≤ s := by omega
      have hs255 : s ≤ 255 := hprof.hs255
      have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
      have hrb0 := hroot 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hrb0
      have hrootRest : ∀ (k : Nat) (hk : k < rbRest.length),
          376000000 ≤ rbRest[k].loShift ∧
          ((rbRest[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u (j0 + 1 + k) ∧
          u (j0 + 1 + k) ≤ ((rbRest[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := fun k hk => by
        have h := hroot (k + 1) (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      unfold checkFenchelCoords at hchk; dsimp only [] at hchk
      cases hbox : (Nat.ble cc.loShift cc.hiShift && Nat.ble cc.wAdr dAdr &&
          checkADRBoxLo s β₁ pbCap lllNat slackNat u0Max24 j0 cc.loShift rb.loShift 0 lnGb lnClamp isFullSD cuts cc.loW &&
          checkADRBoxHi s β₁ pbCap lllNat slackNat u0Max24 j0 cc.hiShift rb.hiShift lnGb lnClamp isFullSD cuts cc.hiW)
      · rw [hbox] at hchk; simp at hchk
      · rw [hbox] at hchk
        simp only [Bool.and_eq_true] at hbox
        rcases hbox with ⟨⟨⟨_, hw_b⟩, hloW_b⟩, hhiW_b⟩
        have hw_le : cc.wAdr ≤ dAdr := Nat.le_of_ble_eq_true hw_b
        have hu_lo : ((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u j0 :=
          checkADRBoxLo_sound hprof hcuts hj0 hj0s (Or.inr hrb0.2.1) (Or.inl rfl) cc.loW hloW_b (fun _ => by omega)
        have hu_hi : u j0 ≤ ((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 :=
          checkADRBoxHi_sound hprof hcuts hj0 hj0s (Or.inr hrb0.2.2) cc.hiW hhiW_b (fun _ => by
            intro hzero
            have hrb_le : ((rb.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ ((rb.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := hrb0.2.1.trans hrb0.2.2
            rw [hzero] at hrb_le
            have : (376000000 : ℝ) ≤ (rb.loShift : ℝ) := by exact_mod_cast hrb0.1
            linarith)
        set wSec := Nat.sub dAdr cc.wAdr
        cases hsec : (match Nat.beq wSec 0 with
            | true => Nat.beq cc.slopeNum 0 && Nat.beq cc.bShiftNum 0
            | false => checkThetaEndNat c cc.loShift cc.fLo24 cc.certLo &&
                       checkThetaEndNat c cc.hiShift cc.fHi24 cc.certHi &&
                       Nat.ble (Nat.add (Nat.mul wSec cc.fLo24) (Nat.mul cc.slopeNum cc.loShift)) cc.bShiftNum &&
                       Nat.ble (Nat.add (Nat.mul wSec cc.fHi24) (Nat.mul cc.slopeNum cc.hiShift)) cc.bShiftNum)
        · rw [hsec] at hchk; simp at hchk
        · rw [hsec] at hchk
          have hsec_bound :
              (wSec : ℝ) * Real.log (theta3 ((c : ℝ) * Real.exp (u j0))) ≤
                ((cc.bShiftNum : ℝ) - (cc.slopeNum : ℝ) * (CUT_SHIFT : ℝ)) / 16777216 -
                (cc.slopeNum : ℝ) * u j0 := by
            by_cases hw0 : wSec = 0
            · rw [hw0] at hsec ⊢; simp only [Nat.beq_refl, Bool.and_eq_true] at hsec
              rw [Nat.eq_of_beq_eq_true hsec.1, Nat.eq_of_beq_eq_true hsec.2]; simp
            · rw [nat_beq_false' hw0] at hsec
              simp only [Bool.and_eq_true] at hsec
              rcases hsec with ⟨⟨⟨hthLo_b, hthHi_b⟩, hL_b⟩, hR_b⟩
              have hthLo := (checkThetaEndNat_sound hthLo_b).2
              have hthHi := (checkThetaEndNat_sound hthHi_b).2
              have hwSecP : (0 : ℝ) < (wSec : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
              have hLR : (wSec : ℝ) * (cc.fLo24 : ℝ) + (cc.slopeNum : ℝ) * (cc.loShift : ℝ) ≤ (cc.bShiftNum : ℝ) := by
                exact_mod_cast Nat.le_of_ble_eq_true hL_b
              have hRR : (wSec : ℝ) * (cc.fHi24 : ℝ) + (cc.slopeNum : ℝ) * (cc.hiShift : ℝ) ≤ (cc.bShiftNum : ℝ) := by
                exact_mod_cast Nat.le_of_ble_eq_true hR_b
              set slR : ℝ := (cc.slopeNum : ℝ) / (wSec : ℝ)
              set bR : ℝ := ((cc.bShiftNum : ℝ) - (cc.slopeNum : ℝ) * (CUT_SHIFT : ℝ)) / ((wSec : ℝ) * 16777216)
              have hL_s : (cc.fLo24 : ℝ) / 16777216 + slR * (((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) ≤ bR := by
                dsimp only [slR, bR]
                rw [show (cc.fLo24 : ℝ) / 16777216 + (cc.slopeNum : ℝ) / (wSec : ℝ) * (((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) =
                    ((wSec : ℝ) * (cc.fLo24 : ℝ) + (cc.slopeNum : ℝ) * (cc.loShift : ℝ) - (cc.slopeNum : ℝ) * (CUT_SHIFT : ℝ)) /
                      ((wSec : ℝ) * 16777216) by field_simp [hwSecP.ne']; ring]
                exact div_le_div_of_nonneg_right (by linarith) (by positivity)
              have hR_s : (cc.fHi24 : ℝ) / 16777216 + slR * (((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) ≤ bR := by
                dsimp only [slR, bR]
                rw [show (cc.fHi24 : ℝ) / 16777216 + (cc.slopeNum : ℝ) / (wSec : ℝ) * (((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) =
                    ((wSec : ℝ) * (cc.fHi24 : ℝ) + (cc.slopeNum : ℝ) * (cc.hiShift : ℝ) - (cc.slopeNum : ℝ) * (CUT_SHIFT : ℝ)) /
                      ((wSec : ℝ) * 16777216) by field_simp [hwSecP.ne']; ring]
                exact div_le_div_of_nonneg_right (by linarith) (by positivity)
              have hsec1 := log_theta3_secant_le hcR hu_lo hu_hi hthLo hthHi hL_s hR_s
              have hmul := mul_le_mul_of_nonneg_left hsec1 hwSecP.le
              have hrhs_eq : (wSec : ℝ) * (bR - slR * u j0) =
                  ((cc.bShiftNum : ℝ) - (cc.slopeNum : ℝ) * (CUT_SHIFT : ℝ)) / 16777216 - (cc.slopeNum : ℝ) * u j0 := by
                dsimp only [bR, slR]; field_simp [hwSecP.ne']
              linarith
          set slT1 := match Nat.beq cc.slopeNum 0 with | true => slT | false => e4Add4 slT j0 cc.slopeNum 0 0 0
          have hslT1 : slT1.WF 4 ∧ e4LinVal s slT1 u = e4LinVal s slT u + (cc.slopeNum : ℝ) * u j0 := by
            dsimp only [slT1]
            by_cases hs0 : cc.slopeNum = 0
            · rw [hs0]; simp [hwfS]
            · rw [nat_beq_false' hs0]
              obtain ⟨hw1, hv1⟩ := e4LinVal_addPt hs255 hwfS u hj0s cc.slopeNum 0
              exact ⟨hw1, by rw [hv1]; simp⟩
          have hIco_split : Finset.Ico j0 (j0 + (cc :: ccRest).length) =
              insert j0 (Finset.Ico (j0 + 1) (j0 + 1 + ccRest.length)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert, List.length_cons]; omega
          have hj0_not : j0 ∉ Finset.Ico (j0 + 1) (j0 + 1 + ccRest.length) := by simp
          by_cases hwa0 : cc.wAdr = 0
          · rw [show Nat.beq cc.wAdr 0 = true from by rw [hwa0]; rfl] at hchk
            obtain ⟨hwS', hwM', hwL', hrest⟩ :=
              checkFenchelCoords_sound hc hdAdr hprof hcuts hrt (j0 + 1) rbRest ccRest
                slT1 slT' (sumSl + cc.slopeNum) sumSl' (sumB + cc.bShiftNum) sumB' sumFZ sumFZ'
                mgn mgn' mgnL mgnL' (by omega) (by simp at hlen; omega) hslT1.1 hwfM hwfL
                hrootRest (by simpa [nat_add_eq] using hchk)
            have hsum_phi : ∑ j ∈ Finset.Ico j0 (j0 + (cc :: ccRest).length), Real.log (theta3 ((c : ℝ) * Real.exp (u j))) =
                Real.log (theta3 ((c : ℝ) * Real.exp (u j0))) +
                ∑ j ∈ Finset.Ico (j0 + 1) (j0 + 1 + ccRest.length), Real.log (theta3 ((c : ℝ) * Real.exp (u j))) := by
              rw [hIco_split, Finset.sum_insert hj0_not]
            have hwSec_eq : wSec = dAdr := by dsimp [wSec]; omega
            rw [hwSec_eq] at hsec_bound
            refine ⟨hwS', hwM', hwL', ?_⟩
            rw [hsum_phi]; push_cast at hrest ⊢; linarith only [hsec_bound, hrest, hslT1.2]
          · rw [nat_beq_false' hwa0] at hchk
            cases hder : (Nat.ble cc.a24 cc.b24 && Nat.ble cc.b24 8388608 &&
                checkThetaDerivLoNat c cc.hiShift cc.a24 cc.certA &&
                checkThetaDerivHiNat c cc.loShift cc.b24 cc.certB &&
                checkThetaEndNat c cc.zShift cc.fZ24 cc.certZ)
            · rw [hder] at hchk; simp at hchk
            · rw [hder] at hchk
              simp only [Bool.and_eq_true] at hder
              rcases hder with ⟨⟨⟨⟨_, _⟩, hcertA⟩, hcertB⟩, hcertZ⟩
              set tInit := e4Add4 .zero j0 cc.wAdr 0 0 0
              cases hfP : foldLamPos s cuts rt cc.a24 cc.lamPos tInit 0 0 mgn with
              | none => rw [hfP] at hchk; simp at hchk
              | some res1 =>
                rw [hfP] at hchk; rcases res1 with ⟨acc1, dotP1, dotM1, mgn1⟩; dsimp only [] at hchk
                cases hfN : foldLamNeg s cuts rt cc.b24 cc.lamNeg acc1 dotP1 dotM1 mgn1 with
                | none => rw [hfN] at hchk; simp at hchk
                | some res2 =>
                  rw [hfN] at hchk; rcases res2 with ⟨tJ, dotP2, dotM2, mgn2⟩; dsimp only [] at hchk
                  cases hsw : sweepE4ADR s lllNat cc.a24 cc.b24 tJ dotP2 dotM2 mgnL with
                  | none => rw [hsw] at hchk; simp at hchk
                  | some res3 =>
                    rw [hsw] at hchk; rcases res3 with ⟨dotPF, dotMF, mgnL1⟩; dsimp only [] at hchk
                    cases hzle : Nat.ble (Nat.add (Nat.mul cc.wAdr cc.zShift) dotPF) (Nat.add (Nat.mul cc.wAdr CUT_SHIFT) dotMF)
                    · rw [hzle] at hchk; simp at hchk
                    · rw [hzle] at hchk; dsimp only [] at hchk
                      have hzNat := Nat.le_of_ble_eq_true hzle
                      have hg_lo : (cc.a24 : ℝ) ≤ 16777216 * negLogThetaDeriv (c : ℝ) (u j0) := by
                        have h1 := (checkThetaDerivLoNat_sound hcertA).2
                        change (cc.a24 : ℝ) / 16777216 ≤ negLogThetaDeriv (c : ℝ) (((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) at h1
                        have h2 := negLogThetaDeriv_antitone (c := (c : ℝ)) hu_hi; linarith
                      have hg_hi : 16777216 * negLogThetaDeriv (c : ℝ) (u j0) ≤ (cc.b24 : ℝ) := by
                        have h1 := (checkThetaDerivHiNat_sound hcertB).2
                        change negLogThetaDeriv (c : ℝ) (((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) ≤ (cc.b24 : ℝ) / 16777216 at h1
                        have h2 := negLogThetaDeriv_antitone (c := (c : ℝ)) hu_lo; linarith
                      obtain ⟨hw0, hval0⟩ := e4LinVal_addPt hs255 (t := .zero) trivial u hj0s cc.wAdr 0
                      rw [e4LinVal_zero] at hval0
                      obtain ⟨hw1, hwM1, slkP, hlinP, hmgnP⟩ :=
                        foldLamPos_spec hs255 hrt hg_lo cc.lamPos tInit acc1 0 dotP1 0 dotM1 mgn mgn1 hw0 hwfM hfP
                      obtain ⟨hw2, hwM2, slkN, hlinN, hmgnN⟩ :=
                        foldLamNeg_spec hs255 hrt hg_hi cc.lamNeg acc1 tJ dotP1 dotP2 dotM1 dotM2 mgn1 mgn2 hw1 hwM1 hfN
                      obtain ⟨hwL1, slkL, hlinL, hmgnL⟩ :=
                        sweepE4ADR_sound hs1 hs255 hw2 hwfL hprof.hlll hg_lo hg_hi hsw
                      have hwaP : (0 : ℝ) < (cc.wAdr : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hwa0)
                      set zExact : ℝ := ((dotMF : ℝ) - (dotPF : ℝ)) / (16777216 * (cc.wAdr : ℝ))
                      have hz_ge : ((cc.zShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ zExact := by
                        dsimp only [zExact]
                        have h1 : (cc.wAdr : ℝ) * (cc.zShift : ℝ) + (dotPF : ℝ) ≤ (cc.wAdr : ℝ) * (CUT_SHIFT : ℝ) + (dotMF : ℝ) := by
                          have h2 : ((cc.wAdr * cc.zShift + dotPF : Nat) : ℝ) ≤ ((cc.wAdr * CUT_SHIFT + dotMF : Nat) : ℝ) := by exact_mod_cast hzNat
                          push_cast at h2; exact h2
                        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [h1]
                      have hphi_zExact : Real.log (theta3 ((c : ℝ) * Real.exp zExact)) ≤ (cc.fZ24 : ℝ) / 16777216 := by
                        have hthZ := (checkThetaEndNat_sound hcertZ).2
                        have hposZ : 0 < theta3 ((c : ℝ) * Real.exp zExact) := by linarith [theta3_ge_one (mul_pos hcR (Real.exp_pos zExact))]
                        have hanti := theta3_antitone (mul_pos hcR (Real.exp_pos _))
                          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz_ge) hcR.le)
                        exact (Real.log_le_log hposZ hanti).trans hthZ
                      have hsubg := log_theta3_subgradient hcR (u j0) zExact
                      have hdiff_eq : (cc.wAdr : ℝ) * (zExact - u j0) = -(slkP + slkN + slkL) := by
                        dsimp only [zExact]
                        have h1 : (cc.wAdr : ℝ) * (((dotMF : ℝ) - (dotPF : ℝ)) / (16777216 * (cc.wAdr : ℝ))) = ((dotMF : ℝ) - (dotPF : ℝ)) / 16777216 := by
                          field_simp [hwaP.ne']
                        simp only [Nat.cast_zero, sub_zero, zero_add] at hval0 hlinP
                        push_cast at hval0 hlinP hlinN hlinL ⊢; linarith only [h1, hval0, hlinP, hlinN, hlinL]
                      have hmgn_combR :
                          ∑ r ∈ Finset.range 1024, ((m5Val mgn2 r - m5Val mgn r : Int) : ℝ) * rowSlackR s cuts rt u r =
                          (∑ r ∈ Finset.range 1024, ((m5Val mgn1 r - m5Val mgn r : Int) : ℝ) * rowSlackR s cuts rt u r) +
                          (∑ r ∈ Finset.range 1024, ((m5Val mgn2 r - m5Val mgn1 r : Int) : ℝ) * rowSlackR s cuts rt u r) := by
                        rw [← Finset.sum_add_distrib]
                        exact Finset.sum_congr rfl fun r _ => by push_cast; ring
                      have hadr_bound :
                          (cc.wAdr : ℝ) * Real.log (theta3 ((c : ℝ) * Real.exp (u j0))) ≤
                            ((cc.wAdr : ℝ) * (cc.fZ24 : ℝ)) / 16777216 -
                            (∑ r ∈ Finset.range 1024, ((m5Val mgn2 r - m5Val mgn r : Int) : ℝ) * rowSlackR s cuts rt u r) / 16777216 -
                            (∑ k ∈ Finset.range (s - 1), ((mgnLVal mgnL1 k - mgnLVal mgnL k : Int) : ℝ) * lllSlackR lllNat u k) / 16777216 := by
                        have h0 : Real.log (theta3 ((c : ℝ) * Real.exp (u j0))) ≤
                            (cc.fZ24 : ℝ) / 16777216 + negLogThetaDeriv (c : ℝ) (u j0) * (zExact - u j0) := by linarith [hsubg, hphi_zExact]
                        have h1 := mul_le_mul_of_nonneg_left h0 hwaP.le
                        have h2 : (cc.wAdr : ℝ) * (negLogThetaDeriv (c : ℝ) (u j0) * (zExact - u j0)) =
                            -(negLogThetaDeriv (c : ℝ) (u j0) * (slkP + slkN + slkL)) := by
                          calc (cc.wAdr : ℝ) * (negLogThetaDeriv (c : ℝ) (u j0) * (zExact - u j0))
                              = negLogThetaDeriv (c : ℝ) (u j0) * ((cc.wAdr : ℝ) * (zExact - u j0)) := by ring
                            _ = negLogThetaDeriv (c : ℝ) (u j0) * (-(slkP + slkN + slkL)) := by rw [hdiff_eq]
                            _ = -(negLogThetaDeriv (c : ℝ) (u j0) * (slkP + slkN + slkL)) := by ring
                        linarith only [h1, h2, hmgnP, hmgnN, hmgnL, hmgn_combR]
                      obtain ⟨hwS', hwM', hwL', hrest⟩ :=
                        checkFenchelCoords_sound hc hdAdr hprof hcuts hrt (j0 + 1) rbRest ccRest
                          slT1 slT' (sumSl + cc.slopeNum) sumSl' (sumB + cc.bShiftNum) sumB'
                          (sumFZ + cc.wAdr * cc.fZ24) sumFZ' mgn2 mgn' mgnL1 mgnL'
                          (by omega) (by simp at hlen; omega) hslT1.1 hwM2 hwL1 hrootRest
                          (by simpa [nat_add_eq, nat_mul_eq] using hchk)
                      have hsum_phi : ∑ j ∈ Finset.Ico j0 (j0 + (cc :: ccRest).length), Real.log (theta3 ((c : ℝ) * Real.exp (u j))) =
                          Real.log (theta3 ((c : ℝ) * Real.exp (u j0))) +
                          ∑ j ∈ Finset.Ico (j0 + 1) (j0 + 1 + ccRest.length), Real.log (theta3 ((c : ℝ) * Real.exp (u j))) := by
                        rw [hIco_split, Finset.sum_insert hj0_not]
                      have hmgn_sp :
                          ∑ r ∈ Finset.range 1024, ((m5Val mgn' r - m5Val mgn r : Int) : ℝ) * rowSlackR s cuts rt u r =
                          (∑ r ∈ Finset.range 1024, ((m5Val mgn2 r - m5Val mgn r : Int) : ℝ) * rowSlackR s cuts rt u r) +
                          (∑ r ∈ Finset.range 1024, ((m5Val mgn' r - m5Val mgn2 r : Int) : ℝ) * rowSlackR s cuts rt u r) := by
                        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by push_cast; ring
                      have hmgnL_sp :
                          ∑ k ∈ Finset.range (s - 1), ((mgnLVal mgnL' k - mgnLVal mgnL k : Int) : ℝ) * lllSlackR lllNat u k =
                          (∑ k ∈ Finset.range (s - 1), ((mgnLVal mgnL1 k - mgnLVal mgnL k : Int) : ℝ) * lllSlackR lllNat u k) +
                          (∑ k ∈ Finset.range (s - 1), ((mgnLVal mgnL' k - mgnLVal mgnL1 k : Int) : ℝ) * lllSlackR lllNat u k) := by
                        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
                      have hwad : (wSec : ℝ) + (cc.wAdr : ℝ) = (dAdr : ℝ) := by
                        dsimp only [wSec]; rw [nat_sub_eq, Nat.cast_sub hw_le]; ring
                      have hj0_tot : (dAdr : ℝ) * Real.log (theta3 ((c : ℝ) * Real.exp (u j0))) =
                          (wSec : ℝ) * Real.log (theta3 ((c : ℝ) * Real.exp (u j0))) +
                          (cc.wAdr : ℝ) * Real.log (theta3 ((c : ℝ) * Real.exp (u j0))) := by rw [← add_mul, hwad]
                      refine ⟨hwS', hwM', hwL', ?_⟩
                      rw [hsum_phi, hmgn_sp, hmgnL_sp]
                      push_cast at hadr_bound hrest ⊢
                      linarith only [hj0_tot, hsec_bound, hadr_bound, hrest, hslT1.2]

private theorem theta3_le_three_adr {c : ℝ} (hc : (9 : ℝ) / 10 ≤ c) : theta3 c ≤ 3 := by
  have hmono : theta3 c ≤ theta3 ((9 : ℝ) / 10) := theta3_antitone (by norm_num) hc
  have hdir := theta3_le_direct (by norm_num : (0 : ℝ) < (9 : ℝ) / 10)
  have he1 : Real.exp (-((9 : ℝ) / 10)) ≤ (10 : ℝ) / 19 := by
    rw [Real.exp_neg]
    have h2 : (19 : ℝ) / 10 ≤ Real.exp ((9 : ℝ) / 10) := by have := Real.add_one_le_exp ((9 : ℝ) / 10); linarith
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
  have he3 : Real.exp (-3 * ((9 : ℝ) / 10)) ≤ (10 : ℝ) / 37 := by
    rw [show -3 * ((9 : ℝ) / 10) = -((27 : ℝ) / 10) by ring, Real.exp_neg]
    have h2 : (37 : ℝ) / 10 ≤ Real.exp ((27 : ℝ) / 10) := by have := Real.add_one_le_exp ((27 : ℝ) / 10); linarith
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
  have hden_pos : (0 : ℝ) < 1 - Real.exp (-3 * ((9 : ℝ) / 10)) := by linarith
  have hdiv : 2 * Real.exp (-((9 : ℝ) / 10)) / (1 - Real.exp (-3 * ((9 : ℝ) / 10))) ≤ 2 := by
    rw [div_le_iff₀ hden_pos]; linarith
  linarith

private theorem checkFenchelADRLeaf_sound {s β₁ pbCap lllNat slackNat u0Max24 nodeCap : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD : Bool}
    {rootBox : List FenchelADRRootBound} {cuts : List (Nat × Bool × Nat)} (cert : FenchelADRLeafCert)
    (_hrLen : rootBox.length = s - 1)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : PolyProfile s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD (fun j => Real.log (gsRatio j)))
    (hroot : ∀ (k : Nat) (hk : k < rootBox.length),
      376000000 ≤ rootBox[k].loShift ∧
      ((rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio (k + 1)) ∧
      Real.log (gsRatio (k + 1)) ≤ ((rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216)
    (hcuts : CutsHold s (fun j => Real.log (gsRatio j)) cuts)
    (hchk : checkFenchelADRLeaf s β₁ pbCap lllNat slackNat u0Max24 nodeCap lnGb lnClamp isFullSD rootBox cuts cert = true) :
    ∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3 := by
  unfold checkFenchelADRLeaf at hchk
  simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hs1_b, hs255_b⟩, hc1_b⟩, hc50_b⟩, hdAdr_b⟩, hcap_b⟩, hlen_b⟩, hcx_b⟩, hbody⟩
  have hs1 : 1 ≤ s := Nat.le_of_ble_eq_true hs1_b
  have hs255 : s ≤ 255 := Nat.le_of_ble_eq_true hs255_b
  have hc1 : 1 ≤ cert.c := Nat.le_of_ble_eq_true hc1_b
  have hc50 : cert.c ≤ 50 := Nat.le_of_ble_eq_true hc50_b
  have hdAdr : 0 < cert.dAdr := Nat.le_of_ble_eq_true hdAdr_b
  have hcap : cert.nodeUB ≤ nodeCap := Nat.le_of_ble_eq_true hcap_b
  have hlen : cert.coords.length = s - 1 := Nat.eq_of_beq_eq_true hlen_b
  have hcxN : (cert.c + 6) * 16777216 ≤ cert.xNum24 := Nat.le_of_ble_eq_true hcx_b
  have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by exact_mod_cast (by omega : 0 < cert.c)
  have hdAdrR : (0 : ℝ) < (cert.dAdr : ℝ) := Nat.cast_pos.mpr hdAdr
  set u : Nat → ℝ := fun j => Real.log (gsRatio j)
  cases hrt : buildRow5Tree s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD cuts 0 cert.rows .empty with
  | none => rw [hrt] at hbody; simp at hbody
  | some rt =>
    rw [hrt] at hbody; dsimp only at hbody
    have hrt_valid := buildRow5Tree_sound hprof hcuts 0 cert.rows .empty rt trivial hrt
    cases hco : checkFenchelCoords s β₁ pbCap lllNat slackNat u0Max24 cert.c cert.dAdr lnGb lnClamp isFullSD cuts rt
        1 rootBox cert.coords .zero 0 0 0 .zero .zero with
    | none => rw [hco] at hbody; simp at hbody
    | some cRes =>
      rw [hco] at hbody; rcases cRes with ⟨slT, sumSl, sumB, sumFZ, mgn1, mgnLll⟩; dsimp only [] at hbody
      cases hf0P : foldLamPos s cuts rt 16777216 cert.lam0Pos slT 0 0 mgn1 with
      | none => rw [hf0P] at hbody; simp at hbody
      | some f01 =>
        rw [hf0P] at hbody; rcases f01 with ⟨acc01, dot0P1, dot0M1, mgn2⟩; dsimp only [] at hbody
        cases hf0N : foldLamNeg s cuts rt 16777216 cert.lam0Neg acc01 dot0P1 dot0M1 mgn2 with
        | none => rw [hf0N] at hbody; simp at hbody
        | some f02 =>
          rw [hf0N] at hbody; rcases f02 with ⟨t0, dot0P2, dot0M2, mgnFinal⟩; dsimp only [] at hbody
          cases hsw0 : sweepE4Lam0 s lllNat t0 mgnLll dot0P2 dot0M2 with
          | none => rw [hsw0] at hbody; simp at hbody
          | some f03 =>
            rw [hsw0] at hbody; rcases f03 with ⟨dot0PF, dot0MF⟩; dsimp only [] at hbody
            simp only [Bool.and_eq_true] at hbody
            rcases hbody with ⟨⟨hall_ge, hconst_b⟩, hexp_b⟩
            have hconstN := Nat.le_of_ble_eq_true hconst_b
            have hroot1 : ∀ (k : Nat) (hk : k < rootBox.length),
                376000000 ≤ rootBox[k].loShift ∧
                ((rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u (1 + k) ∧
                u (1 + k) ≤ ((rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := fun k hk => by
              simpa [Nat.add_comm] using hroot k hk
            obtain ⟨hwSl, hwM1, _, hcoords⟩ :=
              checkFenchelCoords_sound (by omega) hdAdr hprof hcuts hrt_valid 1 rootBox cert.coords
                .zero slT 0 sumSl 0 sumB 0 sumFZ .zero mgn1 .zero mgnLll le_rfl (by omega)
                trivial trivial trivial hroot1 hco
            obtain ⟨hw01, hwM2, slk0P, hlin0P, hmgn0P⟩ :=
              foldLamPos_spec hs255 hrt_valid (g := (16777216 : ℝ)) le_rfl cert.lam0Pos
                slT acc01 0 dot0P1 0 dot0M1 mgn1 mgn2 hwSl hwM1 hf0P
            obtain ⟨_, _, slk0N, hlin0N, hmgn0N⟩ :=
              foldLamNeg_spec hs255 hrt_valid (g := (16777216 : ℝ)) le_rfl cert.lam0Neg
                acc01 t0 dot0P1 dot0P2 dot0M1 dot0M2 mgn2 mgnFinal hw01 hwM2 hf0N
            have hlll0_le := sweepE4Lam0_sound hs1 hs255 hprof.hlll hsw0
            rw [e4LinVal_zero, sub_zero] at hcoords
            have h1len : 1 + cert.coords.length = s := by omega
            rw [h1len] at hcoords
            have hmgn_nonneg : 0 ≤ ∑ r ∈ Finset.range 1024, (m5Val mgnFinal r : ℝ) * rowSlackR s cuts rt u r :=
              Finset.sum_nonneg fun r _ => mul_nonneg (by exact_mod_cast m5AllGe5_sound mgnFinal hall_ge r) (rowSlackR_nonneg hrt_valid r)
            have hmgn_comb :
                (∑ r ∈ Finset.range 1024, ((m5Val mgn1 r - m5Val .zero r : Int) : ℝ) * rowSlackR s cuts rt u r) +
                (∑ r ∈ Finset.range 1024, ((m5Val mgn2 r - m5Val mgn1 r : Int) : ℝ) * rowSlackR s cuts rt u r) +
                (∑ r ∈ Finset.range 1024, ((m5Val mgnFinal r - m5Val mgn2 r : Int) : ℝ) * rowSlackR s cuts rt u r) =
                ∑ r ∈ Finset.range 1024, (m5Val mgnFinal r : ℝ) * rowSlackR s cuts rt u r := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ => by rw [show m5Val .zero r = 0 from m5Sem_zero 5 r]; push_cast; ring
            have hmgnL_zero :
                ∑ k ∈ Finset.range (s - 1), ((mgnLVal mgnLll k - mgnLVal .zero k : Int) : ℝ) * lllSlackR lllNat u k =
                ∑ k ∈ Finset.range (s - 1), (mgnLVal mgnLll k : ℝ) * lllSlackR lllNat u k :=
              Finset.sum_congr rfl fun k _ => by rw [mgnLVal_zero]; simp
            rw [hmgnL_zero] at hcoords
            have hconstR :
                ((cert.dAdr * cert.c * 16777216 : Nat) : ℝ) + (sumB : ℝ) + (sumFZ : ℝ) + (dot0PF : ℝ) ≤
                ((cert.dAdr * cert.xNum24 : Nat) : ℝ) + (sumSl : ℝ) * (CUT_SHIFT : ℝ) + (dot0MF : ℝ) := by
              have h1 : ((cert.dAdr * cert.c * 16777216 + sumB + (sumFZ + dot0PF) : Nat) : ℝ) ≤
                  ((cert.dAdr * cert.xNum24 + sumSl * CUT_SHIFT + dot0MF : Nat) : ℝ) := by exact_mod_cast hconstN
              push_cast at h1 ⊢; linarith only [h1]
            have hsum_log :
                (cert.c : ℝ) + ∑ j ∈ Finset.Ico 1 s, Real.log (theta3 ((cert.c : ℝ) * gsRatio j)) ≤
                  (cert.xNum24 : ℝ) / 16777216 := by
              have hexp_congr : ∑ j ∈ Finset.Ico 1 s, Real.log (theta3 ((cert.c : ℝ) * gsRatio j)) =
                  ∑ j ∈ Finset.Ico 1 s, Real.log (theta3 ((cert.c : ℝ) * Real.exp (u j))) :=
                Finset.sum_congr rfl fun j hj => by dsimp only [u]; rw [Real.exp_log (hpos j (Finset.mem_Ico.mp hj).2)]
              rw [hexp_congr]
              simp only [Nat.cast_zero, sub_zero] at hlin0P hcoords
              have hmul_le : (cert.dAdr : ℝ) * ((cert.c : ℝ) + ∑ j ∈ Finset.Ico 1 s, Real.log (theta3 ((cert.c : ℝ) * Real.exp (u j)))) ≤
                  (cert.dAdr : ℝ) * ((cert.xNum24 : ℝ) / 16777216) := by
                push_cast at hconstR hcoords hlin0P hlin0N hlll0_le hmgn0P hmgn0N hmgn_comb ⊢
                linarith only [hconstR, hcoords, hlin0P, hlin0N, hlll0_le, hmgn0P, hmgn0N, hmgn_comb, hmgn_nonneg]
              exact le_of_mul_le_mul_left hmul_le hdAdrR
            let fZ : Nat → ℝ := fun u0 => if u0 < s then theta3 ((cert.c : ℝ) * gsRatio u0) else 1
            let fP : Nat → ℝ := fun u0 => (fZ u0 - 1) / 2
            have hfZ_ge1 : ∀ u0, 1 ≤ fZ u0 := fun u0 => by
              dsimp only [fZ]; split_ifs with hu
              · exact theta3_ge_one (mul_pos hc_pos (hpos u0 hu))
              · exact le_rfl
            have hg0_ge : (9 : ℝ) / 10 ≤ gsRatio 0 := by
              have hneg : -Real.log (gsRatio 0) ≤ (20000 : ℝ) / 16777216 := hprof.hu0_lo
              have h1 : Real.exp (-Real.log (gsRatio 0)) ≤ Real.exp ((1 : ℝ) / 10) := Real.exp_le_exp.mpr (by linarith)
              have h2 : Real.exp ((1 : ℝ) / 10) ≤ (10 : ℝ) / 9 := by
                have hsub := Real.add_one_le_exp (-(1 : ℝ) / 10)
                have he : Real.exp ((1 : ℝ) / 10) * Real.exp (-(1 : ℝ) / 10) = 1 := by rw [← Real.exp_add]; norm_num
                nlinarith only [hsub, he, Real.exp_pos (-(1 : ℝ) / 10)]
              rw [Real.exp_neg, Real.exp_log (hpos 0 (by omega))] at h1
              have hg0p := hpos 0 (by omega)
              have hm := mul_le_mul_of_nonneg_left (h1.trans h2) hg0p.le
              rw [mul_inv_cancel₀ hg0p.ne'] at hm; linarith
            have hfZ0_le3 : fZ 0 ≤ 3 := by
              dsimp only [fZ]; rw [ite_eq_left (by omega : 0 < s)]
              have hc_ge1 : (1 : ℝ) ≤ (cert.c : ℝ) := by exact_mod_cast hc1
              exact theta3_le_three_adr (by nlinarith only [hc_ge1, hg0_ge])
            have hprod_exp : Real.exp (cert.c : ℝ) * ∏ j ∈ Finset.Ico 1 s, fZ j ≤
                Real.exp ((cert.xNum24 : ℝ) / 16777216) := by
              have hprod_eq : ∏ j ∈ Finset.Ico 1 s, fZ j =
                  Real.exp (∑ j ∈ Finset.Ico 1 s, Real.log (theta3 ((cert.c : ℝ) * gsRatio j))) := by
                rw [Real.exp_sum]
                refine Finset.prod_congr rfl fun j hj => ?_
                have hjs := (Finset.mem_Ico.mp hj).2
                dsimp only [fZ]; rw [ite_eq_left hjs]
                exact (Real.exp_log (by linarith [theta3_ge_one (mul_pos hc_pos (hpos j hjs))])).symm
              rw [hprod_eq, ← Real.exp_add]
              exact Real.exp_le_exp.mpr hsum_log
            have hcxR : (cert.c : ℝ) + 6 ≤ (cert.xNum24 : ℝ) / 16777216 := by
              have h : (((cert.c + 6) * 16777216 : Nat) : ℝ) ≤ (cert.xNum24 : ℝ) := by exact_mod_cast hcxN
              push_cast at h; linarith
            have hexp := (expMulCheckNat_sound hexp_b).2.2
            have hnode_le : Real.exp (cert.c : ℝ) * chernoffSR fZ fP (s - 1) ≤ (cert.nodeUB : ℝ) := by
              have h1 := exp_mul_chernoffSR_le_half_succ_255 hs1 hs255 hcxR hfZ_ge1 hprod_exp
              have h2 : (((s + 1 : Nat) : ℝ) / 2) * Real.exp ((cert.xNum24 : ℝ) / 16777216) ≤ (cert.nodeUB : ℝ) := by
                simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp
                push_cast at hexp ⊢; linarith
              exact h1.trans h2
            exact ⟨{
              c := (cert.c : ℝ), hc_pos := hc_pos, fZ := fZ, fP := fP,
              hfZ_nn := fun u0 => by linarith [hfZ_ge1 u0],
              hfP_nn := fun u0 => by dsimp only [fP]; linarith [hfZ_ge1 u0],
              hfZ := fun u0 hu => by dsimp only [fZ]; simp [hu],
              hfP := fun u0 hu => by dsimp only [fP, fZ]; simp [hu],
              nodeUB := cert.nodeUB, hnodeUB := hnode_le
            }, hcap, by dsimp only; exact_mod_cast hc1, by dsimp only; exact_mod_cast hc50, hfZ0_le3⟩

private theorem checkFenchelADRTree_sound {s β₁ pbCap lllNat slackNat u0Max24 nodeCap : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD : Bool} {rootBox : List FenchelADRRootBound}
    (hrLen : rootBox.length = s - 1)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : PolyProfile s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD (fun j => Real.log (gsRatio j)))
    (hroot : ∀ (k : Nat) (hk : k < rootBox.length),
      376000000 ≤ rootBox[k].loShift ∧
      ((rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio (k + 1)) ∧
      Real.log (gsRatio (k + 1)) ≤ ((rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) :
    ∀ (cuts : List (Nat × Bool × Nat)) (tree : FenchelADRTree),
      CutsHold s (fun j => Real.log (gsRatio j)) cuts →
      checkFenchelADRTree s β₁ pbCap lllNat slackNat u0Max24 nodeCap lnGb lnClamp isFullSD rootBox cuts tree = true →
      ∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3
  | cuts, .leaf cert, hcuts, hchk =>
      checkFenchelADRLeaf_sound cert hrLen hpos hprof hroot hcuts hchk
  | cuts, .split j cutNat leT geT, hcuts, hchk => by
      unfold checkFenchelADRTree at hchk; simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨hj1_b, hjs_b⟩, hle_b⟩, hge_b⟩
      have hj1 : 1 ≤ j := Nat.le_of_ble_eq_true hj1_b
      have hjs : j < s := Nat.le_of_ble_eq_true hjs_b
      rcases le_total (Real.log (gsRatio j)) (((cutNat : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) with hle | hge
      · exact checkFenchelADRTree_sound hrLen hpos hprof hroot ((j, true, cutNat) :: cuts) leT
          ⟨hj1, hjs, by simpa using hle, hcuts⟩ hle_b
      · exact checkFenchelADRTree_sound hrLen hpos hprof hroot ((j, false, cutNat) :: cuts) geT
          ⟨hj1, hjs, by simpa using hge, hcuts⟩ hge_b

private lemma PolyProfile.congr {s β₁ pbCap lllNat slackNat u0Max24 : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD : Bool} {u1 u2 : Nat → ℝ}
    (heq : ∀ j < s, u1 j = u2 j)
    (h : PolyProfile s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD u1) :
    PolyProfile s β₁ pbCap lllNat slackNat u0Max24 lnGb lnClamp isFullSD u2 where
  hβ := h.hβ; hpb_lo := h.hpb_lo; hpb_hi := h.hpb_hi
  hs_lo := h.hs_lo; hs_hi := h.hs_hi; hs255 := h.hs255
  hu0_lo := by rw [← heq 0 (by have := h.hβ; have := h.hs_lo; omega)]; exact h.hu0_lo
  hu0_hi := by rw [← heq 0 (by have := h.hβ; have := h.hs_lo; omega)]; exact h.hu0_hi
  hlll := fun j hj => by rw [← heq j (by omega), ← heq (j + 1) (by omega)]; exact h.hlll j hj
  htrim := by
    have hs1 : 1 ≤ s := by have := h.hβ; have := h.hs_lo; omega
    rw [← heq (s - 1) (by omega), ← heq 0 (by omega)]; exact h.htrim
  hprimal := fun a L hc => by
    have haLs : a + L ≤ s := by
      cases isFullSD <;> simp only [↓reduceIte, Bool.false_eq_true] at hc
      · have := h.hs_lo; rcases hc with ⟨rfl, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · exact hc.2.2.2
    have hL2 : 2 ≤ L := by
      cases isFullSD <;> simp only [↓reduceIte, Bool.false_eq_true] at hc
      · rcases hc with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> exact h2
      · exact hc.2.1
    rw [← heq a (by omega), Finset.sum_congr rfl fun j hj => (heq j (by have := (Finset.mem_Ico.mp hj).2; omega)).symm]
    exact h.hprimal a L hc
  hdual := fun ap i hc => by
    dsimp only []
    have his : i < s := by
      cases isFullSD <;> simp only [↓reduceIte, Bool.false_eq_true] at hc
      · have := h.hs_lo; rcases hc with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · exact hc.2.1
    rw [← heq i his, Finset.sum_congr rfl fun j hj => (heq j (by have := (Finset.mem_Ico.mp hj).2; omega)).symm]
    exact h.hdual ap i hc
  hcl := fun m hm2 hms => by
    rw [Finset.sum_congr rfl fun j hj => (heq j (by have := (Finset.mem_Ico.mp hj).2; omega)).symm]
    exact h.hcl m hm2 hms

theorem chernoffProfile_of_le {s : Nat} {g1 g2 : Nat → ℝ}
    (hg1 : ∀ j < s, 0 < g1 j) (hle : ∀ j < s, g1 j ≤ g2 j) (ch : ChernoffProfile s g1) :
    ∃ ch2 : ChernoffProfile s g2, ch2.nodeUB = ch.nodeUB ∧ ch2.c = ch.c ∧ ch2.fZ 0 = ch.fZ 0 :=
  ⟨{
    c := ch.c, hc_pos := ch.hc_pos, fZ := ch.fZ, fP := ch.fP,
    hfZ_nn := ch.hfZ_nn, hfP_nn := ch.hfP_nn,
    hfZ := fun j hj => (theta3_antitone (mul_pos ch.hc_pos (hg1 j hj))
      (mul_le_mul_of_nonneg_left (hle j hj) ch.hc_pos.le)).trans (ch.hfZ j hj),
    hfP := fun j hj => by
      have hth := theta3_antitone (mul_pos ch.hc_pos (hg1 j hj))
        (mul_le_mul_of_nonneg_left (hle j hj) ch.hc_pos.le)
      linarith [ch.hfP j hj],
    nodeUB := ch.nodeUB, hnodeUB := ch.hnodeUB
  }, rfl, rfl, rfl⟩

theorem fenchelADRBundle_sound {s β₁ pbCap lllNat slackNat nodeCap : Nat}
    {lnGb lnClamp : Nat → Nat} {isFullSD : Bool} (b : FenchelADRBundle)
    (hchk : checkFenchelADRBundle s β₁ pbCap lllNat slackNat nodeCap lnGb lnClamp isFullSD b = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : PolyProfile s β₁ pbCap lllNat slackNat 83886080 lnGb lnClamp isFullSD (fun j => Real.log (gsRatio j))) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) := by
  unfold checkFenchelADRBundle at hchk
  simp only [Bool.and_eq_true, nat_sub_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hs1_b, hs255_b⟩, hrLen_b⟩, hshift_b⟩, hrb_b⟩, htree_b⟩
  have hs1 : 1 ≤ s := Nat.le_of_ble_eq_true hs1_b
  have hrLen : b.rootBox.length = s - 1 := Nat.eq_of_beq_eq_true hrLen_b
  obtain ⟨Δ, hΔ_nn, hprof_shift⟩ := shiftReduce_sound hprof hshift_b
  set gsRatio' : Nat → ℝ := fun j => Real.exp (-Δ) * gsRatio j
  have hpos' : ∀ j < s, 0 < gsRatio' j := fun j hj => mul_pos (Real.exp_pos _) (hpos j hj)
  have hle' : ∀ j < s, gsRatio' j ≤ gsRatio j := fun j hj => by
    have he1 : Real.exp (-Δ) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have h1 := mul_le_mul_of_nonneg_right he1 (hpos j hj).le
    rwa [one_mul] at h1
  have hprof' : PolyProfile s β₁ pbCap lllNat slackNat b.shift.u0Max24 lnGb lnClamp isFullSD (fun j => Real.log (gsRatio' j)) :=
    hprof_shift.congr fun j hj => by
      dsimp only [gsRatio']
      rw [Real.log_mul (Real.exp_pos _).ne' (hpos j hj).ne', Real.log_exp]; ring
  have hroot_all := checkADRRootBoxList_sound hprof' 1 0 b.rootBox le_rfl (by omega) (Or.inl rfl) hrb_b
  have hroot_k : ∀ (k : Nat) (hk : k < b.rootBox.length),
      376000000 ≤ b.rootBox[k].loShift ∧
      ((b.rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio' (k + 1)) ∧
      Real.log (gsRatio' (k + 1)) ≤ ((b.rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := fun k hk => by
    simpa [Nat.add_comm] using hroot_all k hk
  obtain ⟨ch', hcap', hc1', hc50', hf0'⟩ :=
    checkFenchelADRTree_sound hrLen hpos' hprof' hroot_k [] b.tree trivial htree_b
  obtain ⟨ch, hne_ub, hne_c, hne_f0⟩ := chernoffProfile_of_le hpos' hle' ch'
  refine ⟨⟨ch, by rw [hne_ub]; exact hcap', by rw [hne_c]; exact hc1', by rw [hne_c]; exact hc50',
           by rw [hne_f0]; exact hf0'⟩, ?_⟩
  intro j hj
  refine le_trans ?_ (hle' j hj)
  by_cases hj0 : j = 0
  · subst hj0
    have hneg_le : -Real.log (gsRatio' 0) ≤ (160870912 : ℝ) / 16777216 := by linarith [hprof'.hu0_lo]
    have hexp122 := exp_le_122sq_fast (-Real.log (gsRatio' 0)) hneg_le
    rw [Real.exp_neg, Real.exp_log (hpos' 0 hj)] at hexp122
    have hgpos := hpos' 0 hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 122 ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hexp122 hgpos.le
    rw [mul_inv_cancel₀ hgpos.ne'] at hmul; linarith
  · have hk : j - 1 < b.rootBox.length := by omega
    have hr := hroot_k (j - 1) hk
    rw [show j - 1 + 1 = j by omega] at hr
    have hneg_le : -Real.log (gsRatio' j) ≤ (160870912 : ℝ) / 16777216 := by
      have hloR : (376000000 : ℝ) ≤ (b.rootBox[j - 1].loShift : ℝ) := by exact_mod_cast hr.1
      have hshR : (CUT_SHIFT : ℝ) = 536870912 := by unfold CUT_SHIFT; norm_num
      linarith [hr.2.1]
    have hexp122 := exp_le_122sq_fast (-Real.log (gsRatio' j)) hneg_le
    rw [Real.exp_neg, Real.exp_log (hpos' j hj)] at hexp122
    have hgpos := hpos' j hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 122 ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hexp122 hgpos.le
    rw [mul_inv_cancel₀ hgpos.ne'] at hmul; linarith

theorem slideDualProfile144_to_polyProfile_fast {s β₁ pbCap lllNat slackNat : Nat} {u : Nat → ℝ}
    (h : SlideDualProfile144 s β₁ pbCap lllNat slackNat u) :
    PolyProfile s β₁ pbCap lllNat slackNat 83886080 lnGb144Match lnClamp144Match false u where
  hβ := h.hβ; hpb_lo := h.hpb_lo; hpb_hi := h.hpb_hi
  hs_lo := h.hs_lo; hs_hi := h.hs_hi; hs255 := by have := h.hs144; omega
  hu0_lo := h.hu0_lo; hu0_hi := h.hu0_hi; hlll := h.hlll; htrim := h.htrim
  hprimal := fun a L hc => by
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    rcases hc with ⟨rfl, hL2, hLβ⟩ | ⟨rfl, hL2, hLstop⟩
    · have h1 := h.hp0 L hL2 hLβ
      have hL144 : L ≤ 144 := by have := h.hβ128; omega
      simp only [Nat.zero_add]; rw [lnGb144Match_eq hL144, lnGb144Fast_eq hL144]; exact h1
    · have hm_gt : β₁ < β₁ - 1 + L := by have := h.hβ; omega
      have h1 := h.hpb (β₁ - 1 + L) hm_gt hLstop
      dsimp only [] at h1
      have hLb : β₁ - 1 + L - (β₁ - 1) = L := by omega
      have hL144 : L ≤ 144 := by have := h.hs144; omega
      rw [hLb] at h1; rw [lnGb144Match_eq hL144, lnGb144Fast_eq hL144, show β₁ - 1 + 1 = β₁ by have := h.hβ; omega]; exact h1
  hdual := fun ap i hc => by
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    have h1 := h.hdual ap i hc; dsimp only [] at h1 ⊢
    have hL144 : i + 1 - ap ≤ 144 := by
      have := h.hs144; have := h.hs_lo; rcases hc with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    rwa [lnGb144Match_eq hL144, lnGb144Fast_eq hL144]
  hcl := fun m hm2 hms => by
    have hm144 : m ≤ 144 := by have := h.hs144; omega
    rw [lnClamp144Match_eq hm144]; exact h.hcl m hm2 hms

theorem fenchelADRBundle144_to_provider_fast {s β₁ pbCap lllNat slackNat nodeCap : Nat}
    (b : FenchelADRBundle)
    (hchk : checkFenchelADRBundle s β₁ pbCap lllNat slackNat nodeCap lnGb144Match lnClamp144Match false b = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile144 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j))) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) :=
  fenchelADRBundle_sound b hchk hpos (slideDualProfile144_to_polyProfile_fast hprof)

theorem slideDualProfile144_to_polyProfile {s β₁ pbCap lllNat slackNat : Nat} {u : Nat → ℝ}
    (h : SlideDualProfile144 s β₁ pbCap lllNat slackNat u) :
    PolyProfile s β₁ pbCap lllNat slackNat 83886080 lnGb144Fast lnClampNat144 false u where
  hβ := h.hβ; hpb_lo := h.hpb_lo; hpb_hi := h.hpb_hi
  hs_lo := h.hs_lo; hs_hi := h.hs_hi; hs255 := by have := h.hs144; omega
  hu0_lo := h.hu0_lo; hu0_hi := h.hu0_hi; hlll := h.hlll; htrim := h.htrim
  hprimal := fun a L hc => by
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    rcases hc with ⟨rfl, hL2, hLβ⟩ | ⟨rfl, hL2, hLstop⟩
    · have h1 := h.hp0 L hL2 hLβ
      have hln := lnGb144Fast_eq (by have := h.hβ128; omega : L ≤ 144)
      simp only [Nat.zero_add]; rw [hln]; exact h1
    · have hm_gt : β₁ < β₁ - 1 + L := by have := h.hβ; omega
      have h1 := h.hpb (β₁ - 1 + L) hm_gt hLstop
      dsimp only [] at h1
      have hLb : β₁ - 1 + L - (β₁ - 1) = L := by omega
      have hL144 : L ≤ 144 := by have := h.hs144; omega
      have hln := lnGb144Fast_eq hL144
      rw [hLb] at h1; rw [hln, show β₁ - 1 + 1 = β₁ by have := h.hβ; omega]; exact h1
  hdual := fun ap i hc => by
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    have h1 := h.hdual ap i hc; dsimp only [] at h1 ⊢
    have hL144 : i + 1 - ap ≤ 144 := by
      have := h.hs144; have := h.hs_lo; rcases hc with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    rwa [lnGb144Fast_eq hL144]
  hcl := h.hcl

theorem fenchelADRBundle144_to_provider {s β₁ pbCap lllNat slackNat nodeCap : Nat}
    (b : FenchelADRBundle)
    (hchk : checkFenchelADRBundle s β₁ pbCap lllNat slackNat nodeCap lnGb144Fast lnClampNat144 false b = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile144 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j))) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) :=
  fenchelADRBundle_sound b hchk hpos (slideDualProfile144_to_polyProfile hprof)

end HermiteSVP.Gen.FenchelADR
