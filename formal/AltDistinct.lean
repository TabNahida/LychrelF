import AltRead

/-! The outer pair of low letters is ordered. Complementation
reverses this order and preserves the high period and the match. -/
namespace Ribbon.Farey.AltCount
open Overlap
set_option maxHeartbeats 6500000
variable {b x z p q v t m n r i : Nat} {Y A : Word} {w : List Nat} {a : Record}

def Shows (b v m : Nat) (a : Record) :=
  a.1<b ∧ a.2.1<b ∧ a.1≠a.2.1 ∧ a.2.2.length=v ∧
  ∃ Y,Spells a.2.2 Y ∧ Digits b Y ∧ Primitive Y v ∧ Path b a.1 a.2.1 Y m

theorem longest (hb : 4≤b) (hx : x<b) (hz : z<b) (e : x≠z)
    (odd : v%2=1) (p : Period Y v) (r : Path b x z Y (v+4)) : Primitive Y v := by
  obtain ⟨c,d,h⟩ := r
  have a : Digits b (alt x z) := fun i => by unfold alt;split <;> assumption
  refine ⟨p,?_⟩
  intro t q
  have pos : 0<v := by omega
  have dv := Nat.gcd_dvd_left v t
  have o : (Nat.gcd v t)%2=1 := by
    by_cases l : 2 ∣ Nat.gcd v t
    · have := Nat.dvd_trans l dv;omega
    omega
  have lim := largeAlt hb o (alternating e) (Alt.gcdPeriod pos p q) a h
  have := Nat.le_of_dvd pos dv
  rw [show v=Nat.gcd v t by omega]
  exact Nat.gcd_dvd_right v t

theorem cyclic (len : w.length=v) : ∃ Y,Spells w Y ∧ Period Y v := by
  let Y := fun i => w[i%v]?.getD 0
  refine ⟨Y,?_,fun i => by unfold Y;rw [Nat.add_mod_right]⟩
  intro i hi
  unfold Y
  rw [Nat.mod_eq_of_lt (by omega),List.getElem?_eq_getElem hi];rfl

theorem spells_iff (hb : 4≤b) (hx : x<b) (hz : z<b) (e : x≠z) :
    Hit b x z (2*t+1) w ↔ Shows b (2*t+5) (2*t+5+4) (x,z,w) := by
  have hv : 4≤2*t+5 := by omega
  have odd : (2*t+5)%2=1 := by omega
  constructor
  · rintro ⟨len,p,q,f,u⟩
    have l : w.length=2*t+5 := by omega
    obtain ⟨Y,g,a⟩ := cyclic l
    obtain ⟨dy,s⟩ := (decode (b:=b) (x:=x) (z:=z) a g l hv (by omega)).mp
      ⟨p,f,(twice odd l).mpr ⟨q,u⟩⟩
    exact ⟨hx,hz,e,l,Y,g,dy,longest hb hx hz e odd a s,s⟩
  rintro ⟨_,_,_,len,Y,g,dy,py,s⟩
  change w.length=2*t+5 at len
  obtain ⟨p,f,h⟩ := (decode py.1 g len hv (by omega)).mpr ⟨dy,s⟩
  obtain ⟨q,d⟩ := (twice odd len).mp h
  exact ⟨by omega,p,q,f,d⟩

def turn (b x : Nat) := if x<b then b-1-x else x

def flip (b : Nat) (a : Record) : Record :=
  (turn b a.1,turn b a.2.1,a.2.2.map (turn b))

theorem again (b : Nat) (a : Record) : flip b (flip b a)=a := by
  have h (x) : turn b (turn b x)=x := by unfold turn;(repeat' split) <;> omega
  have f : turn b ∘ turn b = id := funext h
  rcases a with ⟨x,z,w⟩
  simp [flip,h,List.map_map,f]

theorem Shows.complemented (h : Shows b v m a) (hb : 2≤b) : Shows b v m (flip b a) := by
  obtain ⟨u,d,e,l,Y,g,dy,py,c,f,w⟩ := h
  have x : turn b a.1=b-1-a.1 := ite_eq_left u
  have z : turn b a.2.1=b-1-a.2.1 := ite_eq_left d
  have dx : Digits b (alt a.1 a.2.1) := fun i => by unfold alt;split <;> assumption
  have low : bar b (alt a.1 a.2.1)=alt (turn b a.1) (turn b a.2.1) := by
    funext i;rw [x,z];unfold bar alt;split <;> rfl
  have k := complement hb dx dy w
  rw [low] at k
  simp only [Shows,flip]
  refine ⟨by omega,by omega,by omega,by simpa using l,bar b Y,?_,bar_digits (by omega) _,
    barPrim dy py,_,_,k⟩
  intro i hi
  rw [List.length_map] at hi
  rw [List.getElem?_map,g i hi];simp [turn,dy i,bar]

theorem double (hb : 2≤b)
    (p : Card (fun a : Record => a.1<a.2.1 ∧ Shows b v m a) n) : Card (Shows b v m) (n+n) := by
  have h := p.image (flip b) (by
    intro x y e;simpa only [again] using congrArg (flip b) e)
  have d := p.union h (by
    rintro w ⟨t,g⟩ ⟨a,⟨l,s⟩,rfl⟩
    have u := s.1;have z := s.2.1
    simp only [flip,turn,ite_eq_left u,ite_eq_left z] at t
    omega)
  apply d.change
  intro x
  constructor
  · rintro (⟨_,g⟩|⟨w,⟨_,e⟩,rfl⟩)
    · exact g
    exact e.complemented hb
  intro g
  by_cases e : x.1<x.2.1
  · exact .inl ⟨e,g⟩
  right
  refine ⟨flip b x,⟨?_,g.complemented hb⟩,again b x⟩
  have u := g.1;have z := g.2.1;have := g.2.2.1
  simp only [flip,turn,ite_eq_left u,ite_eq_left z]
  omega

theorem count (hb : 4≤b) (t : Nat) :
    Card (Shows b (2*t+5) (2*t+5+4)) (2*half b t) := by
  rw [Nat.two_mul (half b t)]
  apply double (by omega)
  apply (ascending hb t).change
  rintro ⟨x,z,w⟩
  constructor
  · rintro ⟨e,h,g⟩
    exact ⟨e,(spells_iff hb (Nat.lt_trans e h) h (Nat.ne_of_lt e)).mp g⟩
  rintro ⟨e,g⟩
  exact ⟨e,g.2.1,(spells_iff hb g.1 g.2.1 g.2.2.1).mpr g⟩

#print axioms count
end Ribbon.Farey.AltCount
