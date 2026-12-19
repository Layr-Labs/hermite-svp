import Submission.Digit32FloorEntryDispatch
import Submission.Digit32FloorEntryDirect
import Submission.Digit32FloorEntryGreater

set_option autoImplicit false
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate Digit32

theorem complete {whole : Image} {regions : Option MemoryRegions} {start heap n m : Nat}
    {s : State} {negative : Bool} (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start) :
    ∃ t steps,steps≤8*n+170 ∧
      (Direct start s t n m negative ∨ Greater start s t n m negative) ∧
      Cps whole regions s t steps := by
  obtain ⟨t,cycles,run,bound,basic,result⟩ := dispatch input bounded placed
  rcases result with ⟨pc,same⟩|⟨pc,less⟩|⟨pc,greater⟩
  · have exit := equal_exit input bounded placed basic pc same
    exact ⟨directJump (equalJump t),cycles+6,by omega,Or.inl exit.1,run.trans exit.2⟩
  · have exit := small_exit input bounded placed basic pc less
    exact ⟨directJump (smallState t),cycles+9,by omega,Or.inl exit.1,run.trans exit.2⟩
  · have exit := greater_exit input bounded placed basic pc greater
    exact ⟨greaterState t (normalizationShift (topD s m).toNat),
      cycles+(4*normalizationShift (topD s m).toNat+23),by omega,Or.inr exit.1,run.trans exit.2.1⟩

end HermiteSVP.Lll.Digit32FloorEntry
