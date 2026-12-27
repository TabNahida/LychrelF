import OneExtension

/-! When the parameter exceeds the base, a second extra step is
impossible. The next leading digit would have to be the residue of
that parameter modulo b. -/
namespace OneShift
open ColumnTape Ordinary
set_option maxHeartbeats 2300000
variable {b d t j x y : Nat} {c : Nat → Nat}

def scaled (b x t : Nat) := (1+(b-1)*t)*x

theorem scale (b x t : Nat) : scaled b x t=x+t*((b-1)*x) := by
  rw [scaled,Nat.add_mul,Nat.one_mul,Nat.mul_comm (b-1),Nat.mul_assoc]

theorem square (hb : 2<b) (x : Nat) : scaled b x (b+1)=b*(b*x) := by
  have f : 1+(b-1)*(b+1)=b*b := by
    have u : (b-1)*b+b=b*b := by rw [←Nat.succ_mul,show (b-1).succ=b by omega]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  rw [scaled,f,Nat.mul_assoc]

theorem leadingUnit (hb : 2<b) (pos : 0<y) (lower : b^d≤y) (short : y<2*b^d) :
    rev b y%b=1 := by
  have h : 1<b := by omega
  have u := Middle.leading h pos
  have v := Middle.within h y
  have l : d<Middle.width h y := by
    by_cases p : Middle.width h y≤d
    · have := Nat.pow_le_pow_right (by omega : 0<b) p
      omega
    omega
  obtain ⟨k,w⟩ : ∃ k, Middle.width h y=k+1 := ⟨Middle.width h y-1,by omega⟩
  have top : Middle.high h y 0=Middle.low h y k := by
    have r := Middle.reflected (Coded.digits h y) (j:=0) (by change 0<Middle.width h y;omega)
    rw [show (Coded.digits h y).length=k+1 from w,Nat.add_sub_cancel,Nat.sub_zero] at r
    exact r
  have a := represent h y
  rw [w,ColumnTape.shift,←top] at a
  have t : Middle.high h y 0=1 := by
    by_cases q : 2≤Middle.high h y 0
    · have e := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0<b) (by omega : d≤k)) q
      rw [Nat.mul_comm _ 2] at e
      omega
    omega
  rw [←opposite h,w,num,t,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem late (hb : 2<b) (pos : 0<x) (hit : orbit b x 1=b*x) (lo : b<t) (hi : t<2*b) :
    rev b (scaled b x t) ≠ t*rev b x := by
  have h : 1<b := by omega
  let d := Middle.width h x
  have sz : 0<d := by
    have k := Middle.leading h pos
    by_cases z : d=0
    · have a : Coded.digits h x=[] := List.eq_nil_of_length_eq_zero z
      simp [Middle.high,a,Middle.atPos] at k
    omega
  have left : b^(d-1)≤x := by
    by_cases e : x<b^(d-1)
    · have p : d≤d-1 := Middle.length_limit h e
      omega
    omega
  have right : rev b x<b^d := by
    rw [Ordinary.reversal h]
    exact EndpointGrowth.word_bound h _
  have e : rev b x=(b-1)*x := by
    change x+rev b x=b*x at hit
    have f : (b-1)*x+x=b*x := by rw [←Nat.succ_mul,show (b-1).succ=b by omega]
    omega
  have one : rev b x%b=1 := by
    obtain ⟨c,g,eq⟩ := necessary hb pos hit
    have a := (g.data hb).2.2
    let D := Ordinary.width b x
    have ge : 4≤D := g.size
    rw [eq] at a
    rw [a,show Ordinary.width b x=D-1+1 by change D=D-1+1; omega]
    rw [num,Nat.add_mul_mod_self_left]
    change input b c (D-1)%b=1
    rw [g.top,Nat.mod_eq_of_lt h]
  have extra : 0<rev b x := by rw [e];exact Nat.mul_pos (by omega) pos
  have low : b^(d+1) ≤ scaled b x t := by
    have a := Nat.mul_le_mul_left b (Nat.mul_le_mul_left b left)
    rw [show b*(b*b^(d-1))=b^(d+1) by
          rw [←Nat.pow_succ',show (d-1).succ=d by omega,←Nat.pow_succ'],←square hb,
        scale] at a
    rw [scale]
    exact Nat.le_trans a (Nat.add_le_add_left (Nat.mul_le_mul_right _ lo) x)
  have cap : scaled b x t<2*b^(d+1) := by
    rw [scale,←e,Nat.pow_succ',←Nat.mul_assoc]
    have p : x≤rev b x := by
      rw [e]
      exact Nat.le_mul_of_pos_left x (by omega)
    have g := Nat.mul_lt_mul_of_pos_left right (by omega : 0<2*b)
    have a := Nat.mul_le_mul_right (rev b x) (by omega : t+1≤2*b)
    rw [Nat.add_mul,Nat.one_mul] at a
    omega
  intro eq
  have f := leadingUnit hb (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) low) low cap
  rw [eq,Nat.mul_mod,one,Nat.mul_one,Nat.mod_mod] at f
  have p : t=b+1 := by
    have m := Nat.mod_add_div t b
    have r : t/b=1 := by
      have l := (Nat.le_div_iff_mul_le (by omega : 0<b)).mpr (by omega : 1*b≤t)
      have u := (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr (by omega : t<2*b)
      omega
    rw [r,Nat.mul_one] at m
    omega
  rw [p,square hb,revTimes hb,revTimes hb] at eq
  have := Nat.mul_lt_mul_of_pos_right (by omega : 1<b+1) extra
  omega

end OneShift
