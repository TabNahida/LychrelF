import AltFive

/-! Realizing the five-column possibilities, and removing a duplicate
state when counting pairs of actual words. -/
namespace Ribbon.Farey.AltCount
open Overlap
set_option maxHeartbeats 8000000
variable {b x z i j k p : Nat}

theorem realize (hb : 5≤b) (lt : x<z) (hz : z<b)
    (h : Type3 b x z p i j k) : Five b x z p i j k := by
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,e⟩|⟨rfl,a⟩
  · refine ⟨3,2,2,0,1,?_⟩;simp [Edge,col];omega
  rcases a with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,g,c⟩|⟨s,g,c⟩|⟨s,g,rfl,rfl,rfl,rfl⟩
  · refine ⟨2,1,2,0,1,?_⟩;simp [Edge,col];omega
  · rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · refine ⟨1,2,2,1,3,?_⟩;simp [Edge,col];omega
    · refine ⟨3,2,2,1,2,?_⟩;simp [Edge,col];omega
    refine ⟨3,2,2,0,0,?_⟩;simp [Edge,col];omega
  · rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,(rfl|⟨rfl,h⟩)⟩
    · refine ⟨3,2,0,0,0,?_⟩;simp [Edge,col];omega
    · refine ⟨3,3,2,0,1,?_⟩;simp [Edge,col];omega
    · refine ⟨3,3,2,1,3,?_⟩;simp [Edge,col];omega
    refine ⟨1,2,0,0,1,?_⟩;simp [Edge,col];omega
  refine ⟨3,2,1,2,1,?_⟩;simp [Edge,col];omega

theorem runFive : (∃ q,Run b x z p q [i,j,k,i,j]) ↔ Five b x z p i j k := by
  simp only [Run]
  constructor
  · rintro ⟨q,l,e,t,f,r,g,s,h,a,w,_⟩
    exact ⟨l,t,r,s,a,e,f,g,h,w⟩
  rintro ⟨l,t,r,s,a,e,f,g,h,w⟩
  exact ⟨a,l,e,t,f,r,g,s,h,a,w,rfl,w.2.1⟩

theorem threePrim (hb : 5≤b) {Y : Word}
    (e : Period Y 3) (g : Spells [i,j,k] Y) (a : Type3 b x z p i j k) : Primitive Y 3 := by
  refine ⟨e,?_⟩
  intro t q
  by_cases w : 3 ∣ t
  · exact w
  have dv := Nat.gcd_dvd_left 3 t
  have f : Nat.gcd 3 t = 1 := by
    have g := Nat.le_of_dvd (by decide : 0<3) dv
    have l := Nat.gcd_pos_of_pos_left t (by decide : 0<3)
    by_cases h : Nat.gcd 3 t=3
    · have a := Nat.gcd_dvd_right 3 t
      rw [h] at a;exact (w a).elim
    by_cases u : Nat.gcd 3 t=2
    · rw [u] at dv;omega
    omega
  have one := Alt.gcdPeriod (by decide) e q
  rw [f] at one
  have i0 : i=Y 0 := by simpa using g 0 (by simp)
  have i1 : j=Y 1 := by simpa using g 1 (by simp)
  have i2 : k=Y 2 := by simpa using g 2 (by simp)
  have h : Y 1=Y 0 := one 0
  have l : Y 2=Y 1 := one 1
  unfold Type3 at a
  omega

theorem fiveIff (hb : 5≤b) (lt : x<z) (hz : z<b) :
    Shows b 3 5 (x,z,[i,j,k]) ↔ ∃ p, Type3 b x z p i j k := by
  constructor
  · rintro ⟨_,_,_,_,Y,g,d,py,s⟩
    obtain ⟨p,q,r⟩ := (decode py.1 g rfl (by decide : 2≤3) (by decide)).mpr ⟨d,s⟩
    exact ⟨p,fiveType hb lt hz (runFive.mp ⟨q,r⟩)⟩
  rintro ⟨p,a⟩
  obtain ⟨q,r⟩ := runFive.mpr (realize hb lt hz a)
  obtain ⟨Y,w,e⟩ := cyclic (w:=[i,j,k]) (v:=3) rfl
  obtain ⟨dy,h⟩ := (decode (b:=b) (x:=x) (z:=z) e w rfl (by decide : 2≤3) (by decide)).mp ⟨p,q,r⟩
  exact ⟨by change x<b;omega,hz,Nat.ne_of_lt lt,rfl,Y,w,dy,threePrim hb e w a,h⟩

#print axioms fiveIff
end Ribbon.Farey.AltCount
