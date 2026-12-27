import BitPulse

/-! Close a repeated carry and turn a finite match into a pair of
infinite words. Reversing a finite segment handles the other order. -/
namespace Ribbon.Binary
open Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
open Farey
variable {u v b m n r t : Nat} {X Y : Word} {c d : Nat → Bool}

theorem shiftPrim (hu : 0<u) (px : Primitive X u) (r : Nat) :
    Primitive (Shift X r) u := by
  refine ⟨shiftPeriod px.1 r,?_⟩
  intro t h
  apply px.2
  apply fromTail (n:=r) hu px.1
  intro i l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_assoc];exact h k

theorem repeated (hu : 0<u) (hv : 0<v) (dx : Digits b X) (dy : Digits b Y)
    (px : Primitive X u) (py : Primitive Y v) (h : Segment b X Y c d m)
    (lt : 0<t) (enough : r+u*v*t≤m)
    (a : c r=c (r+u*v*t)) (z : d r=d (r+u*v*t)) : Realizable b u v := by
  have pos := Nat.mul_pos (Nat.mul_pos hu hv) lt
  have p := shiftPrim hu px r
  have q := shiftPrim hv py r
  have f := mulPeriod (mulPeriod p.1 v) t
  have g : Period (Shift Y r) (u*v*t) := by rw [Nat.mul_comm u v];exact mulPeriod (mulPeriod q.1 u) t
  have seg : Segment b (Shift X r) (Shift Y r) (fun i => c (r+i)) (fun i => d (r+i)) (u*v*t) :=
    fun i l => h (r+i) (by omega)
  exact ⟨_,_,fun _ => dx _,fun _ => dy _,p,q,
    Window.closeLoop pos f g (Nat.le_refl _) seg a z⟩

theorem pigeon : ∀ a b c d e : State,
    a=b ∨ a=c ∨ a=d ∨ a=e ∨ b=c ∨ b=d ∨ b=e ∨ c=d ∨ c=e ∨ d=e := by decide +kernel

theorem stateInj {a f A F : Bool} (e : state a f=state A F) : a=A ∧ f=F := by
  revert a f A F;decide

theorem loop (hu : 0<u) (hv : 0<v) (h : Can b u v (4*(u*v))) :
    Realizable b u v := by
  obtain ⟨X,Y,c,d,dx,dy,p,q,g⟩ := h
  let w := u*v
  let S := fun i => state (c (w*i)) (d (w*i))
  have clash {i j : Nat} (l : i<j) (m : j≤4) (e : S i=S j) : Realizable b u v := by
    obtain ⟨a,z⟩ := stateInj e
    have t : w*i+u*v*(j-i)=w*j := by unfold w;rw [←Nat.mul_add,Nat.add_sub_of_le (by omega : i≤j)]
    apply repeated hu hv dx dy p q g (t:=j-i) (r:=w*i) (by omega)
    · rw [t,Nat.mul_comm 4];exact Nat.mul_le_mul_left w m
    · rw [t];exact a
    rw [t];exact z
  rcases pigeon (S 0) (S 1) (S 2) (S 3) (S 4) with
    e|e|e|e|e|e|e|e|e|e <;> exact clash (by decide) (by decide) e

theorem take (h : Realizable b u v) (m : Nat) : Can b u v m := by
  obtain ⟨X,Y,dx,dy,p,q,c,d,g⟩ := h
  exact ⟨X,Y,c,d,dx,dy,p,q,fun i _ => g i⟩

theorem reverse (hu : 0<u) (hv : 0<v) (h : Realizable b u v) : Realizable b v u :=
  loop hv hu ((take h _).reverse hu hv)

def Exceptional (u v : Nat) := (u=2 ∧ v%6=3) ∨ (v=2 ∧ u%6=3)

theorem oddSide (hu : 2≤u) (hv : 2≤v) (odd : v%2=1) (cop : Nat.Coprime u v)
    (h : Realizable 2 u v) : u=2 ∧ v%6=3 := by
  obtain ⟨_,_,dx,dy,p,q,e⟩ := h
  exact necessity hu hv odd cop dx dy p q e

theorem binaryRule (hu : 2≤u) (hv : 2≤v) (cop : Nat.Coprime u v) :
    Realizable 2 u v ↔ Exceptional u v := by
  constructor
  · intro e
    by_cases h : v%2=1
    · exact .inl (oddSide hu hv h cop e)
    have g : u%2=1 := by
      by_cases g : 2 ∣ u
      · have c := Nat.dvd_gcd g (show 2 ∣ v by omega)
        rw [Nat.coprime_iff_gcd_eq_one.mp cop] at c;omega
      omega
    exact .inr (oddSide hv hu g cop.symm (reverse (by omega) (by omega) e))
  rintro (⟨rfl,f⟩|⟨rfl,f⟩)
  · exact examplePair f
  exact reverse (by decide) (by omega) (examplePair f)

#print axioms binaryRule
end Ribbon.Binary
