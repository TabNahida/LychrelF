import HalfLink

/-! A three-bit necessary condition. The two triples may overlap. -/
namespace Half
open Coded
set_option maxHeartbeats 3600000
variable {x y z : Bits} {a f : Bit}

def front (x : Bits) := value x/2^(x.length-3)
def back (x : Bits) := value x%8
def turn (n : Nat) := n%2*4 + n/2%2*2 + n/4%2

theorem triple (h : 3≤x.length) :
    front x < 8 ∧ back x.reverse = turn (front x) ∧
    front x.reverse = turn (back x) := by
  have aux (u : Bits) (t : 3≤u.length) : front u<8 ∧ back u.reverse=turn (front u) := by
    match u with
    | [] => simp at t
    | [_] => simp at t
    | [_,_] => simp at t
    | i::j::k::w =>
      let d : Bits := [i,j,k]
      have rem : front (d++w) = value d := by
        unfold front
        rw [List.length_append,show d.length=3 by rfl,show 3+w.length-3=w.length by omega,
          value_append,Nat.add_comm,Nat.mul_comm (value d),
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (small w),Nat.zero_add]
      have check : ∀ p q r : Bit,
          value ([p,q,r] : Bits).reverse%8=turn (value [p,q,r]) := by decide
      change front (d++w)<8 ∧ back (d++w).reverse=turn (front (d++w))
      rw [rem]
      refine ⟨small d,?_⟩
      unfold back
      rw [List.reverse_append,value_append,List.length_reverse,show d.length=3 by rfl,
        show (2:Nat)^3=8 by decide,Nat.mul_comm (value w.reverse),Nat.mul_add_mod]
      exact check i j k
  have hp := aux x h
  have hl := aux x.reverse (by simpa)
  have v := hl.1
  have t := hl.2
  rw [List.reverse_reverse] at t
  refine ⟨hp.1,hp.2,?_⟩
  rw [t]
  have e : ∀ n : Fin 8, n.val = turn (turn n.val) := by decide
  exact e ⟨_,v⟩

theorem mulStep (b i j u v w f : Nat) (_p : 0<b)
    (a : u<b) (c : v<b) (d : w<b) (k : f≤1)
    (eq : i*b+u+v+f=j*b+w) : ∃ e : Bit, i+e.val=j := by
  have lo : i≤j := by
    apply Classical.byContradiction;intro m
    have t := Nat.mul_le_mul_right b (show j+1≤i by omega)
    rw [Nat.add_mul,Nat.one_mul] at t
    omega
  have hi : j≤i+1 := by
    apply Classical.byContradiction;intro m
    have t := Nat.mul_le_mul_right b (show i+2≤j by omega)
    rw [Nat.add_mul] at t
    omega
  exact ⟨⟨j-i,by omega⟩,by simp;omega⟩

theorem Row.triple (r : Row a f x y) (h : 3≤x.length) :
    ∃ e : Bit, front x + turn (back x) + e.val=8*a.val+front y ∧
      back y=(back x + turn (front x) + f.val)%8 := by
  let b := 2^(x.length-3)
  have pos : 0<b := Nat.two_pow_pos _
  have full : 2^x.length=8*b := by
    change 2^x.length=2^3*2^(x.length-3)
    rw [← Nat.pow_add,show 3+(x.length-3)=x.length by omega]
  have eq := r.eq
  rw [mirrorSum,full] at eq
  have aux (z : Bits) (l : z.length=x.length) :
      front z * b + value z%b = value z := by
    rw [front,l]
    exact Nat.div_add_mod' _ _
  have k := Half.triple h
  have m : (front x+front x.reverse)*b+value x%b+value x.reverse%b+f.val =
      (8*a.val+front y)*b+value y%b := by
    rw [Nat.add_mul,Nat.add_mul, Nat.mul_comm 8 a.val,Nat.mul_assoc a.val]
    have s := aux x rfl
    have t := aux x.reverse List.length_reverse
    have u := aux y r.len
    omega
  obtain ⟨e,t⟩ := mulStep b _ _ _ _ _ _ pos (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
    (Nat.mod_lt _ pos) (by omega) m
  rw [k.2.2] at t
  refine ⟨e,t,?_⟩
  rw [← k.2.1,back,back,back]
  have d := congrArg (·%8) eq
  rw [Nat.mul_left_comm, Nat.add_comm (8*(a.val*b)),Nat.add_mul_mod_self_left] at d
  omega

theorem frontFirst (h : 3≤x.length) :
    front ((1:Bit)::x)=4+front x/2 ∧ back ((1:Bit)::x)=back x := by
  have e : 2^x.length=8*2^(x.length-3) := by
    change 2^x.length=2^3*2^(x.length-3)
    rw [← Nat.pow_add,show 3+(x.length-3)=x.length by omega]
  simp only [front,back,headVal,show (1:Bit).val=1 by rfl,Nat.one_mul,List.length_cons]
  rw [e,show x.length+1-3=x.length-3+1 by omega,Nat.pow_succ,← Nat.div_div_eq_div_mul]
  rw [Nat.add_comm (8*_),(Nat.mul_comm 8 _),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  constructor <;> omega

theorem frontLast (h : 3≤x.length) :
    front (x++[(0:Bit)])=front x ∧ back (x++[(0:Bit)])=(2*back x)%8 := by
  simp only [front,back,value_append,List.length_append,List.length_cons,List.length_nil,
    show value [(0:Bit)]=0 by rfl,Nat.add_zero,Nat.zero_add,Nat.pow_one]
  rw [show x.length+1-3=x.length-3+1 by omega,Nat.pow_succ,
    Nat.mul_div_mul_right _ _ (by decide)]
  omega

#print axioms Row.triple
end Half
