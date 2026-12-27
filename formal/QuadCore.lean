import SlowRegime

/-! Arithmetic on fixed-width quaternary centers, including leading zeros. -/
namespace Quaternary
open Coded
abbrev Digit := Fin 4
abbrev Bit := Fin 2
abbrev Tape := Word 4
theorem base : 1 < (4:Nat) := by decide
set_option maxHeartbeats 2200000
variable {x y z u v : Tape} {a b c f : Digit} {i j n : Nat}

abbrev frame (a : Digit) (x : Tape) (b : Digit) : Tape := a::x++[b]
abbrev pad (x : Tape) := frame 3 x 0
def pads (x : Tape) : Nat → Tape
  | 0 => x
  | k+1 => pad (pads x k)

theorem small (u : Tape) : value u < 4^u.length := EndpointGrowth.word_bound base u
theorem headVal (a : Digit) (x : Tape) : value (a::x) = a.val*4^x.length+value x := by
  change value ([a]++x)=_
  rw [value_append]
  rfl

theorem frameLen (a : Digit) (x : Tape) (b : Digit) :
    (frame a x b).length=x.length+2 := by simp [frame]

theorem frameVal (a : Digit) (x : Tape) (b : Digit) :
    value (frame a x b) = (a.val*4^x.length+value x)*4+b.val := by
  change value ((a::x)++[b])=_
  rw [value_append,headVal]
  rfl

theorem frameSum (a : Digit) (x : Tape) (b : Digit) :
    mirrorSum (frame a x b) =
    (a.val+b.val)*4^x.length*4 + mirrorSum x*4 + (a.val+b.val) := by
  have e : (frame a x b).reverse=frame b x.reverse a := by simp [frame]
  rw [mirrorSum,e,frameVal,frameVal,List.length_reverse,mirrorSum,Nat.add_mul (a.val) (b.val) (4^x.length)]
  omega

theorem unique (l : x.length=y.length) (v : value x=value y) : x=y := by
  have e : value ((1:Digit)::x) = value ((1:Digit)::y) := by rw [headVal,headVal,l,v]
  have m (w : Tape) : digits base (value ((1:Digit)::w)) = ((1:Digit)::w).reverse :=
    (fromLow_correct base _ (by rw [List.reverse_reverse];exact Nat.zero_lt_one)).2
  have f := congrArg List.reverse ((m x).symm.trans ((congrArg (digits base) e).trans (m y)))
  simpa using f

theorem split (x : Tape) (h : 2≤x.length) : ∃ a u b, x=frame a u b := by
  cases x with
  | nil => simp at h
  | cons a t =>
    generalize e : t.reverse=z
    have l : 0<z.length := by rw [← e,List.length_reverse];simp at h;omega
    have f := congrArg List.reverse e
    rw [List.reverse_reverse] at f
    match z with
    | [] => simp at l
    | d::w => exact ⟨a,w.reverse,d,by simp [frame,f]⟩

@[simp] theorem padsLen (x : Tape) (k : Nat) : (pads x k).length=x.length+2*k := by
  induction k with
  | zero => simp [pads]
  | succ k ih => rw [pads,pad,frameLen,ih];omega

theorem frameInj {d e : Digit} (h : frame a x f=frame d y e) :
    a=d ∧ x=y ∧ f=e := by
  simp only [frame,List.cons_append,List.cons.injEq] at h
  have t := congrArg List.reverse h.2
  simp only [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,
    List.cons.injEq] at t
  exact ⟨h.1,List.reverse_inj.mp t.2,t.1⟩

/-- Prescribe a high outgoing bit and a low incoming bit. -/
structure Row (a f : Bit) (x z : Tape) : Prop where
  len : z.length=x.length
  eq : mirrorSum x+f.val=a.val*4^x.length+value z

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

variable {A F : Bit} {l d : Digit}

theorem Row.split (h : Row A F (frame l x d) y) :
    ∃ H v e k L, y=frame H v e ∧ Row k L x v ∧
      l.val+d.val+k.val=4*A.val+H.val ∧ l.val+d.val+F.val=4*L.val+e.val := by
  obtain ⟨H,v,e,rfl⟩ := Quaternary.split y (by rw [h.len,frameLen];omega)
  have len := h.len
  rw [frameLen,frameLen] at len
  have g : v.length=x.length := by omega
  have eq := h.eq
  rw [frameSum,frameLen,Nat.pow_add,frameVal,g,show (4:Nat)^2=16 by decide,
    ← Nat.mul_assoc A.val (4^x.length) 16] at eq
  let L : Bit := ⟨(l.val+d.val+F.val)/4,by omega⟩
  have lo : l.val+d.val+F.val=4*L.val+e.val := by unfold L;dsimp;omega
  have t := small x.reverse
  rw [List.length_reverse] at t
  have u := small v
  rw [g] at u
  have q : (l.val+d.val)*4^x.length+value x+value x.reverse+L.val=
      (4*A.val+H.val)*4^x.length+value v := by
    rw [Nat.add_mul (4*A.val),Nat.mul_assoc 4]
    unfold mirrorSum at eq
    omega
  obtain ⟨k,b⟩ := mulStep _ _ _ _ _ _ _ (Nat.pow_pos (by decide : 0<4)) (small x) t u (by omega) q
  rw [←b,Nat.add_mul (l.val+d.val)] at q
  exact ⟨H,v,e,k,L,rfl,⟨g,by unfold mirrorSum;omega⟩,b,lo⟩


end Quaternary
