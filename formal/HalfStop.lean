import HalfMove

/-! End-of-word rules. Types 0, 1, 2 stand for empty, [0], [1]. -/
namespace Half
open Coded
set_option maxHeartbeats 2400000
variable {x y z : Bits} {a f i j : Bit} {p q : Gate}

theorem frameInj {d e : Bit} (h : frame a x f=frame d y e) :
    a=d ∧ x=y ∧ f=e := by
  simp only [frame,List.cons_append,List.cons.injEq] at h
  have t := congrArg List.reverse h.2
  simp only [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,
    List.cons.injEq] at t
  exact ⟨h.1,List.reverse_inj.mp t.2,t.1⟩

def empty (p : Gate) := p.A=p.F ∧ p.a=p.f
def single (p : Gate) (i : Bit) := p.A=i ∧ p.a=p.F
instance (p : Gate) : Decidable (empty p) := by unfold empty;infer_instance
instance (p : Gate) (i : Bit) : Decidable (single p i) := by unfold single;infer_instance

theorem Row.nil (h : Row a f [] x) : a=f ∧ x=[] := by
  obtain rfl : x=[] := List.length_eq_zero_iff.mp h.len
  have e := h.eq
  change 0+f.val=a.val*1+0 at e
  exact ⟨Fin.ext (by omega),rfl⟩

theorem Row.one (h : Row a f [i] x) : a=i ∧ x=[f] := by
  obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp h.len
  have e := h.eq
  change i.val+i.val+f.val=a.val*2+l.val at e
  have g : l=f := Fin.ext (by omega)
  exact ⟨Fin.ext (by omega),by rw [g]⟩

theorem Output.nil (h : Output p [] x) : empty p ∧ x=[p.z] := by
  obtain ⟨w,rfl,d,u,v⟩ := h
  obtain ⟨a,rfl⟩ := u.nil
  obtain ⟨b,rfl⟩ := v.nil
  exact ⟨⟨a,b⟩,rfl⟩

theorem Output.one (h : Output p [i] x) : single p i ∧ x=[p.z,p.f] := by
  obtain ⟨w,rfl,d,u,v⟩ := h
  obtain ⟨a,rfl⟩ := u.one
  obtain ⟨b,rfl⟩ := v.one
  exact ⟨⟨a,b⟩,rfl⟩

def endsAt (p q : Gate) (c : Nat) : List (Nat × Nat) :=
  if c=0 then
    if empty p ∧ single q p.z then [(q.z.val+q.f.val,0)] else []
  else
    if single p (remBit (c-1)) then
      (moves q (p.z.val+p.f.val)).flatMap fun (t,r) =>
        if empty r then [(t,r.z.val+1)] else []
    else []

theorem Window.nil (h : Window p q [] (frame i [] j)) :
    (i.val+j.val,0) ∈ endsAt p q 0 := by
  obtain ⟨m,a,b⟩ := h
  obtain ⟨g,rfl⟩ := a.nil
  obtain ⟨k,e⟩ := b.one
  obtain ⟨rfl,_,rfl⟩ := frameInj (show frame i [] j=frame q.z [] q.f from e)
  unfold endsAt
  rw [ite_eq_left rfl,ite_eq_left (And.intro g k)]
  exact List.mem_cons_self

theorem Window.one (h : Window p q [a] (frame i [f] j)) :
    (i.val+j.val,f.val+1) ∈ endsAt p q (a.val+1) := by
  obtain ⟨m,u,v⟩ := h
  obtain ⟨g,rfl⟩ := u.one
  obtain ⟨H,w,l,r,e,b,k⟩ := Output.split (x:=[]) (i:=p.z) (j:=p.f) v
  obtain ⟨rfl,rfl,rfl⟩ := frameInj e
  obtain ⟨d,t⟩ := b.nil
  unfold endsAt
  rw [ite_eq_right (by omega),show remBit (a.val+1-1)=a by apply Fin.ext;unfold remBit;dsimp;omega,
    ite_eq_left g]
  refine List.mem_flatMap.mpr ⟨_,k,?_⟩
  dsimp only
  rw [ite_eq_left d,List.singleton_inj.mp t]
  exact List.mem_cons_self

#print axioms Window.one
end Half
