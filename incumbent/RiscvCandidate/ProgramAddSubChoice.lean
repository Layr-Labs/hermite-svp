import RiscvCandidate.ProgramAddSubSelected

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open ProgramAddSubFrame

def chosenLeft (mode : Mode) (left right : List Nat) : List Nat :=
  if mode = .subtractRight then right else left

def chosenRight (mode : Mode) (left right : List Nat) : List Nat :=
  if mode = .subtractRight then left else right

def chosenSign (mode : Mode) (leftSign rightSign subtract : Bool) : Bool :=
  if mode = .subtractRight then rightSign ^^ subtract else leftSign

def modeAdd (mode : Mode) : Bool := decide (mode = .add)

def signedResultValue (subtract leftSign rightSign : Bool) (left right : List Nat) : Int :=
  signedLimbValue leftSign left +
    if subtract then -signedLimbValue rightSign right else signedLimbValue rightSign right

theorem chosen_max (mode : Mode) (left right : List Nat) :
    max (chosenLeft mode left right).length (chosenRight mode left right).length =
      max left.length right.length := by
  unfold chosenLeft chosenRight
  split <;> simp [Nat.max_comm]

theorem chosen_ordered (leftSign rightSign subtract : Bool) (left right : List Nat) :
    let mode := chooseMode leftSign rightSign subtract (limbValue left) (limbValue right)
    modeAdd mode = false →
      limbValue (chosenRight mode left right) ≤ limbValue (chosenLeft mode left right) := by
  dsimp only
  unfold chooseMode
  split
  · simp [modeAdd]
  · split
    · simp [modeAdd, chosenLeft, chosenRight]
      omega
    · split <;> simp [modeAdd, chosenLeft, chosenRight] <;> omega

theorem chosen_value (leftSign rightSign subtract : Bool) (left right : List Nat) :
    let mode := chooseMode leftSign rightSign subtract (limbValue left) (limbValue right)
    arithmeticValue (modeAdd mode) (chosenSign mode leftSign rightSign subtract)
        (chosenLeft mode left right) (chosenRight mode left right) =
      signedResultValue subtract leftSign rightSign left right := by
  dsimp only
  by_cases same : leftSign = (rightSign ^^ subtract)
  · simp only [chooseMode, if_pos same]
    cases leftSign <;> cases rightSign <;> cases subtract <;>
      simp_all [chosenLeft, chosenRight, chosenSign, modeAdd,
        arithmeticValue, signedResultValue, signedLimbValue] <;> omega
  · by_cases less : limbValue left < limbValue right
    · simp only [chooseMode, if_neg same, if_pos less]
      cases leftSign <;> cases rightSign <;> cases subtract <;>
        simp_all [chosenLeft, chosenRight, chosenSign, modeAdd,
          arithmeticValue, signedResultValue, signedLimbValue] <;> omega
    · by_cases greater : limbValue right < limbValue left
      · simp only [chooseMode, if_neg same, if_neg less, if_pos greater]
        cases leftSign <;> cases rightSign <;> cases subtract <;>
          simp_all [chosenLeft, chosenRight, chosenSign, modeAdd,
            arithmeticValue, signedResultValue, signedLimbValue] <;> omega
      · simp only [chooseMode, if_neg same, if_neg less, if_neg greater]
        have equal : limbValue left = limbValue right := by omega
        cases leftSign <;> cases rightSign <;> cases subtract <;>
          simp_all [chosenLeft, chosenRight, chosenSign, modeAdd,
            arithmeticValue, signedResultValue, signedLimbValue] <;> omega

theorem chosen_zero (leftSign rightSign subtract : Bool) (left right : List Nat)
    (zero : chooseMode leftSign rightSign subtract (limbValue left) (limbValue right) = .zero) :
    signedResultValue subtract leftSign rightSign left right = 0 := by
  have value := chosen_value leftSign rightSign subtract left right
  dsimp only at value
  rw [zero] at value
  have equal : limbValue left = limbValue right := by
    unfold chooseMode at zero
    split_ifs at zero <;> simp_all <;> omega
  simpa [modeAdd, chosenLeft, chosenRight, chosenSign, arithmeticValue, equal] using value.symm

end HermiteSVP.RiscvCandidate.ProgramAddSub
