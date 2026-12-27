import SlowRegime

/-! The binary middle always has its prescribed width, including leading zeros. -/
namespace Half
open Coded
abbrev Bit := Fin 2
abbrev Bits := Word 2
theorem base : 1 < (2:Nat) := by decide
set_option maxHeartbeats 2200000
variable {x y z u v : Bits} {a b c f : Bit} {i j n : Nat}

abbrev frame (a : Bit) (x : Bits) (b : Bit) : Bits := a::x++[b]
abbrev pad (x : Bits) := frame 1 x 0
def pads (x : Bits) : Nat → Bits
  | 0 => x
  | k+1 => pad (pads x k)

theorem small (u : Bits) : value u < 2^u.length := EndpointGrowth.word_bound base u
theorem headVal (a : Bit) (x : Bits) : value (a::x) = a.val*2^x.length+value x := by
  change value ([a]++x)=_
  rw [value_append]
  rfl

theorem frameLen (a : Bit) (x : Bits) (b : Bit) :
    (frame a x b).length=x.length+2 := by simp [frame]

theorem frameVal (a : Bit) (x : Bits) (b : Bit) :
    value (frame a x b) = (a.val*2^x.length+value x)*2+b.val := by
  change value ((a::x)++[b])=_
  rw [value_append,headVal]
  rfl

theorem frameSum (a : Bit) (x : Bits) (b : Bit) :
    mirrorSum (frame a x b) =
    (a.val+b.val)*2^x.length*2 + mirrorSum x*2 + (a.val+b.val) := by
  have e : (frame a x b).reverse=frame b x.reverse a := by simp [frame]
  rw [mirrorSum,e,frameVal,frameVal,List.length_reverse,mirrorSum,Nat.add_mul (a.val) (b.val) (2^x.length)]
  omega

theorem unique (l : x.length=y.length) (v : value x=value y) : x=y := by
  have e : value ((1:Bit)::x) = value ((1:Bit)::y) := by rw [headVal,headVal,l,v]
  have m (w : Bits) : digits base (value ((1:Bit)::w)) = ((1:Bit)::w).reverse :=
    (fromLow_correct base _ (by rw [List.reverse_reverse];exact Nat.zero_lt_one)).2
  have f := congrArg List.reverse ((m x).symm.trans ((congrArg (digits base) e).trans (m y)))
  simpa using f

theorem split (x : Bits) (h : 2≤x.length) : ∃ a u b, x=frame a u b := by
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

@[simp] theorem padsLen (x : Bits) (k : Nat) : (pads x k).length=x.length+2*k := by
  induction k with
  | zero => simp [pads]
  | succ k ih => rw [pads,pad,frameLen,ih];omega

theorem padsAdd (x : Bits) (i j : Nat) : pads (pads x i) j=pads x (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pads,ih,Nat.add_succ,pads]

theorem padsInj (h : pads x i=pads y i) : x=y := by
  induction i with
  | zero => exact h
  | succ i ih =>
    simp only [pads,pad,frame,List.cons_append,List.cons.injEq,true_and] at h
    exact ih (List.append_cancel_right h)

/-- Prescribe a high outgoing bit and a low incoming bit. -/
structure Row (a f : Bit) (x z : Bits) : Prop where
  len : z.length=x.length
  eq : mirrorSum x+f.val=a.val*2^x.length+value z

def Raw (a f c b : Bit) (x z : Bits) :=
  ∃ u, Row a f x u ∧ Row c b u z

def Step (x z : Bits) := ∃ y, z=(1:Bit)::y ∧ Raw 1 0 0 1 x y

theorem Row.unique (h : Row a f x u) (k : Row a f x v) : u=v := by
  exact Half.unique (h.len.trans k.len.symm) (Nat.add_left_cancel (h.eq.symm.trans k.eq))

theorem Row.extend (h : Row a f x u) (l : Bit) :
    Row a f (frame l x (1-l)) (frame (1-a) u (1-f)) := by
  have one (d : Bit) : (1-d).val+d.val=1 := by
    revert d;decide
  constructor
  · rw [frameLen,frameLen,h.len]
  · rw [frameSum,frameVal,h.len,frameLen,Nat.pow_add,Nat.add_comm l.val,one]
    have e := congrArg (· * 2^x.length) (one a)
    rw [Nat.add_mul,Nat.one_mul] at e
    have y := h.eq
    have z := one f
    rw [show (2:Nat)^2=4 by decide,← Nat.mul_assoc a.val (2^x.length) 4]
    omega

theorem Row.peel (h : Row a f (frame c x (1-c)) u) :
    ∃ v, Row a f x v ∧ u=frame (1-a) v (1-f) := by
  have lim := small u
  have m := h.eq
  have e : c.val+(1-c).val=1 := (by decide : ∀ d : Bit, d.val+(1-d).val=1) c
  rw [h.len,frameLen,Nat.pow_add] at lim
  rw [frameSum,frameLen,Nat.pow_add,e,Nat.one_mul] at m
  rw [show (2:Nat)^2=4 by decide,← Nat.mul_assoc a.val (2^x.length) 4] at m
  have ea : a.val*2^x.length=0 ∨ a.val*2^x.length=2^x.length := by
    rcases (by omega : a.val=0 ∨ a.val=1) with u|u <;> simp [u]
  have cap : mirrorSum x+2≤2*2^x.length := by
    have g := small x.reverse
    rw [List.length_reverse] at g
    have q := small x
    unfold mirrorSum; omega
  let v := mirrorSum x+f.val-a.val*2^x.length
  obtain ⟨z,l,q⟩ := EndpointGrowth.fixed_width base x.length v (by unfold v;omega)
  have r : Row a f x z := ⟨l,by rw [q];unfold v;omega⟩
  exact ⟨z,r,h.unique (r.extend c)⟩

theorem Step.size (h : Step x y) : y.length=x.length+1 := by
  obtain ⟨z,rfl,u,p,q⟩ := h
  rw [List.length_cons,q.len,p.len]

theorem Step.sum (h : Step x y) (k : Step u v) (l : x.length=u.length)
    (e : mirrorSum x=mirrorSum u) : y=v := by
  obtain ⟨t,rfl,m,p,q⟩ := h
  obtain ⟨s,rfl,d,g,a⟩ := k
  have h' : Row 1 0 x d := ⟨g.len.trans l.symm,by rw [l,e];exact g.eq⟩
  have f := p.unique h'
  subst d;rw [q.unique a]

theorem Step.unique (h : Step x y) (k : Step x z) : y=z := h.sum k rfl rfl

theorem Step.up (h : Step x y) : Step (pad x) (pad y) := by
  obtain ⟨z,rfl,u,p,q⟩ := h
  exact ⟨frame 1 z 0,rfl,frame 0 u 1,p.extend 1,q.extend 0⟩

theorem Step.down (h : Step (pad x) y) : ∃ z, Step x z ∧ y=pad z := by
  obtain ⟨z,rfl,u,p,q⟩ := h
  obtain ⟨d,m,rfl⟩ := Row.peel (c:=1) p
  obtain ⟨w,g,rfl⟩ := Row.peel (c:=0) q
  exact ⟨1::w,⟨w,rfl,d,m,g⟩,rfl⟩

theorem Step.lift (h : Step x y) (i : Nat) : Step (pads x i) (pads y i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih.up

theorem Step.strip (h : Step (pads x i) y) : ∃ z, Step x z ∧ y=pads z i := by
  induction i generalizing y with
  | zero => exact ⟨y,h,rfl⟩
  | succ i ih =>
    obtain ⟨u,l,rfl⟩ := Step.down h
    obtain ⟨v,k,rfl⟩ := ih l
    exact ⟨v,k,rfl⟩

#print axioms Step.strip
end Half
