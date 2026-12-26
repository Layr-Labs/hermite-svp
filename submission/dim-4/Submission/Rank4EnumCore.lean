import Submission.Rank4EnumPrepRaw
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64 W64_mul W64_add W64_slt_iff)
set_option maxHeartbeats 0
set_option maxRecDepth 8192

structure EnumCore (s : State) (b : Columns4) : Prop where
  recs : RecordMatches s eb 4 b
  gram : PrefixCache3 s eb
  hb : s.getReg .x15=eb
  ho : s.getReg .x11=eo

def enumOutput (s : State) : Vec4 := ((om s 0).toInt,(om s 1).toInt,(om s 2).toInt,(om s 3).toInt)

structure EnumBest (s : State) (q : Vec4) : Prop where
  norm : em s 456=W64 (norm4 q)
  output : enumOutput s=q
  cap : norm4 q≤68718428164

theorem enum_decode (s : State) :
    riscvDimensionOutput 4 4 A B s=officialVec (enumOutput s) := by
  funext i
  rw [decode_output4 (by decide) (by decide) (by decide)]
  fin_cases i <;> rfl

theorem enum_vec_equal {s t : State} {o : Nat}
    (m : ∀ a≤24, em t (o+a)=em s (o+a)) : workVec t eb o=workVec s eb o := by
  unfold workVec
  have h := m 0 (by decide)
  simp only [Nat.add_zero] at h
  change workWord t eb o=workWord s eb o at h
  rw [h,show workWord t eb (o+8)=_ from m 8 (by decide),
    show workWord t eb (o+16)=_ from m 16 (by decide),
    show workWord t eb (o+24)=_ from m 24 (by decide)]
  rfl

theorem EnumCore.frame {s t : State} {b : Columns4} (h : EnumCore s b)
    (b15 : t.getReg .x15=s.getReg .x15) (b11 : t.getReg .x11=s.getReg .x11)
    (m : ∀ o<208, em t o=em s o) : EnumCore t b := by
  have ve (j : Nat) (hj : j<4) : workVec t eb (40*j)=workVec s eb (40*j) :=
    enum_vec_equal (fun a ha => m _ (by omega))
  refine ⟨?_,?_,b15.trans h.hb,b11.trans h.ho⟩
  · intro j hj
    obtain ⟨a,c,d⟩ := h.recs j hj
    exact ⟨(ve j hj).trans a,(m (40*j+32) (by omega)).trans c,d⟩
  · have a := ve 0 (by decide)
    have c := ve 1 (by decide)
    have b := ve 2 (by decide)
    change workVec t eb 0=workVec s eb 0 at a
    change workVec t eb 40=workVec s eb 40 at c
    change workVec t eb 80=workVec s eb 80 at b
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [show workWord t eb 160=_ from m 160 (by decide),a]; exact h.gram.a
    · rw [show workWord t eb 168=_ from m 168 (by decide),c]; exact h.gram.c
    · rw [show workWord t eb 176=_ from m 176 (by decide),b]; exact h.gram.b
    · rw [show workWord t eb 184=_ from m 184 (by decide),a,c]; exact h.gram.g
    · rw [show workWord t eb 192=_ from m 192 (by decide),a,b]; exact h.gram.f
    · rw [show workWord t eb 200=_ from m 200 (by decide),c,b]; exact h.gram.h

theorem EnumBest.frame {s t : State} {q : Vec4} (h : EnumBest s q)
    (hn : em t 456=em s 456) (hm : ∀ i<4, om t i=om s i) : EnumBest t q := by
  refine ⟨hn.trans h.norm,?_,h.cap⟩
  unfold enumOutput
  rw [hm 0 (by decide),hm 1 (by decide),hm 2 (by decide),hm 3 (by decide)]
  exact h.output

theorem enum_norm_fit {q : Vec4} (h : norm4 q≤81*68718428164) : Fits64 (norm4 q) := by
  unfold Fits64
  have := norm4_nonneg q
  omega

theorem enum_norm_scaled (w : Vec4) (n : Int) :
    norm4 (vsmul n w)=n^2*norm4 w := by simp only [vsmul,norm4,dot4]; ring

theorem enum_scaled_cap {w : Vec4} {n : Nat} (hn : n≤9)
    (hw : norm4 w≤68718428164) : norm4 (vsmul n w)≤81*68718428164 := by
  rw [enum_norm_scaled]
  have h0 : 0≤(n:Int) := by positivity
  have h9 : (n:Int)≤9 := by exact_mod_cast hn
  have hsq : (n:Int)^2≤81 := by nlinarith only [mul_nonneg (show 0≤9-(n:Int) by omega) (show 0≤9+(n:Int) by omega)]
  exact (mul_le_mul_of_nonneg_right hsq (norm4_nonneg w)).trans (mul_le_mul_of_nonneg_left hw (by norm_num))

theorem enum_W64_nat (n : Nat) : W64 (n:Int)=BitVec.ofNat 64 n := by rfl

theorem enum_out_copy {s t : State} {o : Nat}
    (a : om t 0=em s o) (b : om t 1=em s (o+8))
    (c : om t 2=em s (o+16)) (d : om t 3=em s (o+24)) :
    enumOutput t=workVec s eb o := by
  unfold enumOutput workVec
  rw [a,b,c,d]
  rfl

theorem EFrame.core {s t : State} {os : List Word} (h : EFrame s t os)
    (safe : ∀ o<208, workAddr eb o∉os) : ∀ o<208, em t o=em s o :=
  fun o ho => h _ (safe o ho)

theorem enum_core_high {o a : Nat} (ho : o<208) (ha : 208≤a) (ha' : a<464) :
    workAddr eb o≠workAddr eb a := workAddr_distinct eb (by omega) (by omega) (by omega)

theorem enum_core_out {o i : Nat} (ho : o<208) (hi : i<4) :
    workAddr eb o≠outputAddr 4 4 i :=
  output_scratch_ne (by decide : 0<4) (by decide : 4≤4) (by decide : 4≤4) hi (by omega)

theorem EFrame.output {s t : State} {os : List Word} (h : EFrame s t os)
    (safe : ∀ i<4, outputAddr 4 4 i∉os) : ∀ i<4, om t i=om s i :=
  fun i hi => h _ (safe i hi)

end HermiteSVP.Rank4Research
