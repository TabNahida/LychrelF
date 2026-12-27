import BitTriple

/-! An odd high period in a coprime binary match forces the low
side to alternate. Each use of complementation changes both words. -/
namespace Ribbon.Binary
open Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable {u v i : Nat} {X Y : Word}

theorem shiftPeriod (p : Period X u) (s) : Period (Shift X s) u := by
  intro i;unfold Shift;rw [←Nat.add_assoc,p]

theorem shiftVar (hu : 0<u) (p : Period X u) (h : ¬FlatWord X) (s) :
    ¬FlatWord (Shift X s) := by
  intro e
  have f : Period X 1 := by
    apply fromTail (n:=s) hu p
    intro j g
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le g
    rw [Nat.add_assoc];exact (e (a+1)).trans (e a).symm
  apply h
  intro i
  rw [←periodic_mod f i,Nat.mod_one]

theorem unbar (dx : Digits 2 X) (p : Period (bar 2 X) u) : Period X u := by
  intro i
  have t := p i;unfold bar at t
  have := dx i;have := dx (i+u);omega

theorem barBoth (dx : Digits 2 X) (dy : Digits 2 Y) (e : Produced 2 X Y) :
    Produced 2 (bar 2 X) (bar 2 Y) := by
  obtain ⟨c,d,k⟩ := e
  exact ⟨fun i => !(c i),fun i => !(d i),fun i =>
    Farey.complement (by decide) dx dy (c:=c) (d:=d) (m:=i+1) (fun j _ => k j) i (by omega)⟩

theorem repeatBit (hu : 0<u) (px : Period X u) (dx : Digits 2 X)
    (nx : ¬FlatWord X) (no : ¬Period X 2) :
    ∃ i,(X i=1 ∧ X (i+1)=0 ∧ X (i+2)=0) ∨ (X i=0 ∧ X (i+1)=1 ∧ X (i+2)=1) := by
  let W : Word := fun i => if X i=X (i+1) then 1 else 0
  have p : Period W u := by
    intro i;unfold W;rw [px i,show i+u+1=i+1+u by omega,px]
  obtain ⟨k,e,f⟩ := zero_exit hu px nx (zeros dx nx)
  have z : W k=0 := by simp [W,e,Ne.symm f]
  have w : ¬FlatWord W := by
    intro l
    have d (i) : X i≠X (i+1) := by
      have a := (l i).trans (l k).symm
      rw [z] at a;simp [W] at a;exact a
    apply no
    intro i
    change X (i+1+1)=X i
    have := d i;have := d (i+1)
    have := dx i;have := dx (i+1);have := dx (i+1+1);omega
  obtain ⟨i,a,b⟩ := zero_exit hu p w ⟨k,z⟩
  simp [W] at a b
  change X (i+1)=X (i+2) at b
  have := dx i;have := dx (i+1)
  exact ⟨i,by omega⟩

theorem threeFrom (hu : 0<u) (hv : 0<v) (odd : v%2=1) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits 2 X) (dy : Digits 2 Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (e : Produced 2 X Y)
    (x : X i=1) (z : X (i+1)=0) (r : X (i+2)=0) : Period Y 3 := by
  have g : Produced 2 (Shift X i) (Shift Y i) := by
    obtain ⟨c,d,t⟩ := e
    exact ⟨fun j => c (i+j),fun j => d (i+j),fun j => t (i+j)⟩
  have a := shiftPeriod px i
  have b := shiftPeriod py i
  have d : Digits 2 (Shift X i) := fun _ => dx _
  have f : Digits 2 (Shift Y i) := fun _ => dy _
  obtain ⟨_,_,A,B,s,g,h,_,l,t⟩ := splitTones hu hv odd cop a b d f
    (shiftVar hu px nx i) (shiftVar hv py ny i) g
  have y := anchored hv b d f g h l t x z r
  apply fromTail (n:=i) hv py
  intro j k
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le k
  rw [Nat.add_assoc];exact y m

theorem atThree (hu : 0<u) (_hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (q : Period Y 3)
    (dx : Digits 2 X) (dy : Digits 2 Y) (e : Produced 2 X Y)
    (x : Y i=1) (z : Y (i+1)=0) (r : Y (i+2)=0) : Period X 6 := by
  obtain ⟨c,d,h⟩ := e
  have k : Fit 2 Y (bar 2 X) :=
    ⟨fun j => state (c j) (d j),fun j => Line.of_column (by decide) (dx j) (h j).1 (h j).2⟩
  have g := free hu cop py (bar_period 2 px) k
  exact tripleHigh hu px q dx dy g (i+1) z r ((q i).trans x)

theorem necessity (hu : 2≤u) (hv : 2≤v) (odd : v%2=1) (cop : Nat.Coprime u v)
    (dx : Digits 2 X) (dy : Digits 2 Y)
    (p : Primitive X u) (q : Primitive Y v) (e : Produced 2 X Y) :
    u=2 ∧ v%6=3 := by
  have a : 0<u := by omega
  have b : 0<v := by omega
  have l := p.varied hu
  have k := q.varied hv
  obtain ⟨_,d,_⟩ := splitTones a b odd cop p.1 q.1 dx dy l k e
  refine ⟨?_,by omega⟩
  have dv : u ∣ 2 := by
    apply p.2
    apply Classical.byContradiction;intro f
    have t : Period Y 3 := by
      obtain ⟨i,⟨x,z,r⟩|⟨x,z,r⟩⟩ := repeatBit a p.1 dx l f
      · exact threeFrom a b odd cop p.1 q.1 dx dy l k e x z r
      apply unbar dy
      exact threeFrom a b odd cop (bar_period 2 p.1) (bar_period 2 q.1)
        (bar_digits (by decide) _) (bar_digits (by decide) _) (bar_var dx l) (bar_var dy k)
        (barBoth dx dy e) (i:=i) (by simp [bar,x]) (by simp [bar,z]) (by simp [bar,r])
    have w : ¬Period Y 2 := by intro s;have := Nat.le_of_dvd (by decide : 0<2) (q.2 _ s);omega
    have g : Period X 6 := by
      obtain ⟨i,⟨x,z,r⟩|⟨x,z,r⟩⟩ := repeatBit b q.1 dy k w
      · exact atThree a b cop p.1 q.1 t dx dy e x z r
      apply unbar dx
      exact atThree a b cop (bar_period 2 p.1) (bar_period 2 q.1) (bar_period 2 t)
        (bar_digits (by decide) _) (bar_digits (by decide) _) (barBoth dx dy e)
        (i:=i) (by simp [bar,x]) (by simp [bar,z]) (by simp [bar,r])
    have m := p.2 _ g
    have w := Nat.le_of_dvd (by decide : 0<6) m
    have not3 : ¬3 ∣ u := by
      intro e
      have c := Nat.dvd_gcd e d
      rw [Nat.coprime_iff_gcd_eq_one.mp cop] at c;omega
    rcases show u=2 ∨ u=4 ∨ u=5 by omega with rfl|rfl|rfl
    · exact f p.1
    · exact (by decide : ¬4 ∣ 6) m
    exact (by decide : ¬5 ∣ 6) m
  have := Nat.le_of_dvd (by decide : 0<2) dv;omega

#print axioms necessity
end Ribbon.Binary
