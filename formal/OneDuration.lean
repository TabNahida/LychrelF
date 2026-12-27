import OneLimit

/-! The maximum lifetime of the multiplier rule, including the exact
second shift in Mersenne bases. -/
namespace OneShift
open Ordinary
set_option maxHeartbeats 2400000
variable {b d t x j : Nat} {c : Nat → Nat}

theorem mult (hb : 2<b) (hit : orbit b x 1=b*x) : rev b x=(b-1)*x := by
  change x+rev b x=b*x at hit
  have m : (b-1)*x+x=b*x := by
    rw [←Nat.succ_mul,show (b-1).succ=b by omega]
  omega

theorem notAtBase (hb : 2<b) (pos : 0<x) : rev b (scaled b x b)≠b*rev b x := by
  have h : 1<b := by omega
  have u : 0<scaled b x b := by rw [scale];omega
  have g := Middle.leading h u
  have len : 0<Middle.width h (scaled b x b) := by
    by_cases p : Middle.width h (scaled b x b)=0
    · have l : Coded.digits h (scaled b x b)=[] := List.eq_nil_of_length_eq_zero p
      simp [Middle.high,l,Middle.atPos] at g
    omega
  intro eq
  have n := congrArg (·%b) eq
  have m : Middle.high h (scaled b x b) 0<b := Middle.small h _ _
  obtain ⟨k,e⟩ : ∃ k, Middle.width h (scaled b x b)=k+1 :=
    ⟨Middle.width h (scaled b x b)-1,by omega⟩
  rw [←ColumnTape.opposite h,e,ColumnTape.num,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt m,Nat.mul_mod_right] at n
  omega

theorem nextScaled (hb : 2<b) (hit : orbit b x 1=b*x) (t : Nat) :
    scaled b x t+rev b (scaled b x t)=scaled b x (2*t) ↔ rev b (scaled b x t)=t*rev b x := by
  rw [mult hb hit]
  rw [scale,scale,Nat.mul_assoc 2]
  omega

theorem Mask.duration (h : Mask d c) (hb : 2<b) (fit : 2^j≤b) (over : b<2^(j+1)) :
    (orbit b (seed b d c) (j+2)=scaled b (seed b d c) (2^(j+1))) ↔
      2^j<b ∧ Wide d c := by
  by_cases eq : 2^j=b
  · have z := h.realize hb
    have p := (h.data hb).1
    have f : orbit b (seed b d c) (j+1)=scaled b (seed b d c) (2^j) := formula hb p z fit
    rw [orbit,f,Nat.pow_succ',eq,nextScaled hb z]
    exact iff_of_false (notAtBase hb p) (fun e => Nat.lt_irrefl b e.1)
  have lt : 2^j<b := by omega
  have f := h.bonus hb over lt
  exact ⟨fun x => ⟨lt,f.mp x⟩,fun x => f.mpr x.2⟩

theorem stops (hb : 2<b) (pos : 0<x) (hit : orbit b x 1=b*x)
    (fit : 2^j≤b) (over : b<2^(j+1)) (extra : orbit b x (j+2)=scaled b x (2^(j+1))) :
    orbit b x (j+3)≠scaled b x (2^(j+2)) := by
  have lt : 2^j<b := by
    obtain ⟨c,h,e⟩ := necessary hb pos hit
    rw [←e] at extra
    exact ((h.duration hb fit over).mp extra).1
  have hi : 2^(j+1)<2*b := by rw [Nat.pow_succ'];omega
  rw [orbit,extra,show 2^(j+2)=2*2^(j+1) from Nat.pow_succ',ne_eq,nextScaled hb hit]
  exact late hb pos hit over hi

theorem advance (b x n t : Nat) :
    orbit b (orbit b x n) t=orbit b x (n+t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit,ih,Nat.add_succ,orbit]

theorem mersenne (h : Mask d c) (hb : 2<b) (eq : 2^(j+1)=b+1) :
    orbit b (b*seed b d c) (j+1)=b*(b*seed b d c) ↔ Wide d c := by
  have s := eq
  rw [Nat.pow_succ'] at s
  have f := h.bonus hb (by omega : b<2^(j+1)) (by omega : 2^j<b)
  have a : orbit b (b*seed b d c) (j+1)=orbit b (seed b d c) (j+2) := by
    rw [←h.realize hb,advance,show 1+(j+1)=j+2 by omega]
  rw [a,←square hb,←eq]
  exact f

#print axioms Mask.duration
#print axioms stops
#print axioms mersenne
end OneShift
