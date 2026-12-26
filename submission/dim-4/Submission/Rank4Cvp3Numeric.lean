import Submission.Rank4Cvp3LeafBounds
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

theorem Cvp3Physical.first_ratio {p : ThirdContext} (h : Cvp3Physical p) :
    |p.firstNum|≤8388608*p.firstDen := by
  obtain ⟨hd,eq⟩ := h.first_rel
  have hd' : 0<(p.firstDen:ℚ) := by exact_mod_cast hd
  have hm := mul_le_mul_of_nonneg_left h.tri.t3_bound hd'.le
  have he : |(p.firstNum:ℚ)|≤8388608*(p.firstDen:ℚ) := by
    rw [eq,abs_mul,abs_of_pos hd']
    linarith
  exact_mod_cast he

theorem Cvp3Physical.second_ratio {p : ThirdContext} (h : Cvp3Physical p)
    {k : Word} (hk : |(k.toInt:ℚ)-p.geo.t3|≤2) : |p.num k|≤8388608*p.den := by
  have hd : 0<(p.den:ℚ) := by exact_mod_cast h.den_pos
  have hm := mul_le_mul_of_nonneg_left (h.tri.t2slice_bound hk) hd.le
  have hh : |(p.num k:ℚ)|≤8388608*(p.den:ℚ) := by
    rw [h.second_rel k,abs_mul,abs_of_pos hd]
    linarith
  exact_mod_cast hh

theorem rational_center_error {N D : Int} {t : ℚ} {q : Word}
    (hd : 0<D) (eq : (N:ℚ)=(D:ℚ)*t)
    (err : 100*|N-q.toInt*D|≤51*D) : 100*|t-(q.toInt:ℚ)|≤51 := by
  have hd' : 0<(D:ℚ) := by exact_mod_cast hd
  have hh : (100:ℚ)*|(N:ℚ)-(q.toInt:ℚ)*(D:ℚ)|≤51*(D:ℚ) := by exact_mod_cast err
  rw [eq,show (D:ℚ)*t-(q.toInt:ℚ)*(D:ℚ)=(D:ℚ)*(t-(q.toInt:ℚ)) by ring,abs_mul,abs_of_pos hd'] at hh
  apply le_of_mul_le_mul_left _ hd'
  linarith

theorem Cvp3Physical.first_center_error {p : ThirdContext} (h : Cvp3Physical p) {q : Word}
    (err : 100*|p.firstNum-q.toInt*p.firstDen|≤51*p.firstDen) :
    100*|p.geo.t3-(q.toInt:ℚ)|≤51 :=
  rational_center_error h.first_rel.1 h.first_rel.2 err

theorem Cvp3Physical.second_center_error {p : ThirdContext} (h : Cvp3Physical p)
    {k q : Word} (err : SecondCenterGood p k q) :
    100*|p.geo.t2-p.geo.m32*(k.toInt:ℚ)-(q.toInt:ℚ)|≤51 :=
  rational_center_error h.den_pos (h.second_rel k) err

theorem Cvp3Physical.den_fit {p : ThirdContext} (h : Cvp3Physical p) : p.den < (2^128 : Nat) := by
  have ha := h.aPos
  have hac := h.ac
  have hcb := h.cb
  have hcap := h.bCap
  have ac : p.a.toInt*p.c.toInt≤68718428164*68718428164 := by
    exact mul_le_mul (by omega) (by omega) (by omega) (by decide)
  unfold ThirdContext.den
  push_cast
  norm_num
  nlinarith only [ac,sq_nonneg p.g.toInt]

theorem Cvp3Physical.num_fit {p : ThirdContext} (h : Cvp3Physical p) {k : Word}
    (hk : |(k.toInt:ℚ)-p.geo.t3|≤2) : -(2:Int)^127≤p.num k ∧ p.num k<2^127 := by
  obtain ⟨hx,hy,hn⟩ := h.adjust_bounds hk
  have ax : |p.adjX k|≤(2:Int)^63 := abs_le.mpr ⟨hx.1,by have := hx.2; omega⟩
  have ay : |p.adjY k|≤(2:Int)^63 := abs_le.mpr ⟨hy.1,by have := hy.2; omega⟩
  have ha := h.aPos
  have hac := h.ac
  have hcb := h.cb
  have hcap := h.bCap
  have hg := h.gauss
  have aabs : |p.a.toInt|≤68718428164 := by rw [abs_of_pos ha]; omega
  have gabs : |p.g.toInt|≤68718428164 := by have := abs_nonneg p.g.toInt; omega
  have m1 : |p.a.toInt*p.adjY k|≤68718428164*(2:Int)^63 := by
    rw [abs_mul]; exact mul_le_mul aabs ay (abs_nonneg _) (by decide)
  have m2 : |p.g.toInt*p.adjX k|≤68718428164*(2:Int)^63 := by
    rw [abs_mul]; exact mul_le_mul gabs ax (abs_nonneg _) (by decide)
  have hh := abs_sub (p.a.toInt*p.adjY k) (p.g.toInt*p.adjX k)
  have hl := neg_abs_le (p.num k)
  have hu := le_abs_self (p.num k)
  unfold ThirdContext.num at *
  omega

theorem Cvp3Physical.q3_bounds {p : ThirdContext} (h : Cvp3Physical p)
    (stored : p.d2=BitVec.ofInt 128 p.den)
    {k : Word} (hk : |(k.toInt:ℚ)-p.geo.t3|≤2) : Q3Bounds p k := by
  obtain ⟨hx,hy,hn⟩ := h.adjust_bounds hk
  refine ⟨hx,hy,hn,h.den_pos,h.den_fit,stored,h.num_fit hk,h.second_ratio hk,?_⟩
  intro q err
  have e := h.second_center_error err
  obtain ⟨_,w0,w1,w2⟩ := center_word_window h.den_pos (h.second_ratio hk) err
  refine ⟨h.leaf_bounds hk ?_,h.leaf_bounds hk ?_,h.leaf_bounds hk ?_⟩
  · apply window_error e
    rw [w0]
    norm_num
  · apply window_error e
    rw [w1]
    simp
  · apply window_error e
    rw [w2]
    norm_num

theorem entryContext_first {s : State} {base target : Word} :
    (entryThirdContext s base target).firstNum=entryNum s base target ∧
    (entryThirdContext s base target).firstDen=entryDen s base target := ⟨rfl,rfl⟩

theorem entryContext_den_stored {s : State} {base target : Word} :
    (entryThirdContext s base target).d2=BitVec.ofInt 128 (entryThirdContext s base target).den := by
  unfold entryThirdContext ThirdContext.den
  dsimp only
  simp only [BitVec.signExtend, ← BitVec.ofInt_mul, ← ofInt_sub128,pow_two]

theorem cvp3_search_physical {s : State} {base target : Word}
    (h : Cvp3Physical (entryThirdContext s base target)) : Cvp3SearchBounds s base target := by
  let p := entryThirdContext s base target
  change Cvp3Physical p at h
  have e : p.firstNum=entryNum s base target ∧ p.firstDen=entryDen s base target := entryContext_first
  have hden : 0<entryDen s base target := e.2 ▸ h.first_rel.1
  have ratio : |entryNum s base target|≤8388608*entryDen s base target := by rw [← e.1,← e.2]; exact h.first_ratio
  refine ⟨?_,hden,ratio,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    have ha := h.aPos
    have hac := h.ac
    have hcb := h.cb
    have hcap := h.bCap
    have hg := h.gauss
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change |p.a.toInt|≤(2:Int)^40
      rw [abs_of_pos ha]; omega
    · change |p.c.toInt|≤(2:Int)^40
      rw [abs_of_pos (ha.trans_le hac)]; omega
    · change |p.b.toInt|≤(2:Int)^40
      rw [abs_of_pos (ha.trans_le (hac.trans hcb))]; omega
    · change |p.g.toInt|≤(2:Int)^40
      have := abs_nonneg p.g.toInt; omega
    · change |p.f.toInt|≤(2:Int)^40
      have := h.fCap; omega
    · change |p.h.toInt|≤(2:Int)^40
      have := h.hCap; omega
    · change |p.x.toInt|≤(2:Int)^40
      have := h.xCap; omega
    · change |p.y.toInt|≤(2:Int)^40
      have := h.yCap; omega
    · change |p.z.toInt|≤(2:Int)^40
      have := h.zCap; omega
  · intro q good
    have err : 100*|p.firstNum-q.toInt*p.firstDen|≤51*p.firstDen := by rw [e.1,e.2]; exact good
    have er := h.first_center_error err
    obtain ⟨_,w0,w1,w2⟩ := center_word_window hden ratio good
    have stored := entryContext_den_stored (s := s) (base := base) (target := target)
    refine ⟨h.q3_bounds stored ?_,h.q3_bounds stored ?_,h.q3_bounds stored ?_⟩
    · apply window_error er
      rw [w0]; norm_num
    · apply window_error er
      rw [w1]; simp
    · apply window_error er
      rw [w2]; norm_num

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_search_physical
