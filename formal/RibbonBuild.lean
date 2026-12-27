import RibbonObstruction

/-! Constructing both exact periods at once. Three output digits suffice
even when the two periods have only one common factor. -/
namespace Ribbon
open Overlap
set_option maxHeartbeats 6000000

def Primitive (X : Word) (u : Nat) := Period X u ∧ ∀ t, Period X t → u ∣ t

def Realizable (b u v : Nat) :=
  ∃ L H, Digits b L ∧ Digits b H ∧ Primitive L u ∧ Primitive H v ∧ Produced b L H

variable {b u v t : Nat} {X : Word}

theorem Primitive.varied (h : Primitive X u) (hu : 2≤u) : ¬FlatWord X := by
  intro e
  have := Nat.dvd_one.mp (h.2 1 fun i => (e (i+1)).trans (e i).symm)
  omega

namespace Build

def mark (p i : Nat) : Nat := if 2<p ∧ p ∣ i then 1 else 0
def base (u v i : Nat) := if u=2 then i%2 else if v=2 then 1-i%2 else 1

def low (u v : Nat) : Word := fun i => base u v i + mark u i - mark u (i+2)
def high (u v : Nat) : Word := fun i => base u v i + mark v (i+3) - mark v (i+1)

def bit (u v i : Nat) := decide (mark u i + mark v (i+1) = 1)

theorem one (p i : Nat) : mark p i = 1 ↔ 2<p ∧ p ∣ i := by
  unfold mark; split <;> simp_all

theorem small (p i : Nat) : mark p i ≤ 1 := by unfold mark;split <;> omega

theorem smallBase (u v i : Nat) : base u v i ≤ 1  := by
  unfold base; split; · omega
  split <;> omega

theorem twoLeft (g : 1<Nat.gcd u v) (h : u=2) : 2 ∣ v := by
  have d := Nat.gcd_dvd_left u v
  have := Nat.le_of_dvd (by omega : 0<u) d
  rw [show 2=Nat.gcd u v by omega]
  exact Nat.gcd_dvd_right u v

theorem twoRight (g : 1<Nat.gcd u v) (h : v=2) : 2 ∣ u :=
  twoLeft (by rw [Nat.gcd_comm];exact g) h

theorem separate (g : 1<Nat.gcd u v) (i : Nat) :
    mark u i + mark v (i+1) ≤ 1 := by
  have := small u i
  have := small v (i+1)
  apply Classical.byContradiction
  intro e
  have x := (one u i).mp (by omega)
  have y := (one v (i+1)).mp (by omega)
  have d := Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_right u v) y.2)
    (Nat.dvd_trans (Nat.gcd_dvd_left u v) x.2)
  have := Nat.dvd_one.mp (show Nat.gcd u v ∣ 1 by simpa using d)
  omega

theorem room (g : 1<Nat.gcd u v) (i : Nat) :
    mark u (i+2)+mark v (i+1) ≤ base u v i := by
  have h := separate (by rw [Nat.gcd_comm];exact g : 1<Nat.gcd v u) (i+1)
  change mark v (i+1) + mark u (i+2) ≤ 1 at h
  unfold base
  split
  · rename_i e
    have := twoLeft g e
    by_cases y : mark v (i+1)=1
    · have := Nat.dvd_trans this ((one _ _).mp y).2
      omega
    have f := small v (i+1)
    have t := one u (i+2)
    have := small u (i+2)
    omega
  split
  · rename_i e
    have := twoRight g e
    by_cases x : mark u (i+2)=1
    · have := Nat.dvd_trans this ((one _ _).mp x).2
      omega
    have f := small u (i+2)
    have t := one v (i+1)
    have := small v (i+1)
    omega
  omega

theorem bitVal (g : 1<Nat.gcd u v) (i : Nat) :
    (bit u v i).toNat = mark u i + mark v (i+1) := by
  have := separate g i
  unfold bit
  by_cases e : mark u i + mark v (i+1) = 1
  · rw [e];rfl
  rw [show mark u i + mark v (i+1) = 0 by omega];rfl

theorem make (g : 1<Nat.gcd u v) (hb : 3≤b) :
    Produced b (low u v) (high u v) := by
  refine ⟨bit u v,fun i => bit u v (i+1),?_⟩
  intro i
  have := room g i
  have := smallBase u v i
  unfold Column low high
  simp only [bitVal g i,bitVal g (i+2),Nat.add_assoc, Nat.reduceAdd]
  have z : b*(bit u v (i+1)).toNat ≤ b := by
    cases bit u v (i+1) <;> simp
  omega

theorem marked (p : Nat) : Period (mark p) p := by
  intro i; simp only [mark,←Nat.dvd_add_iff_left (Nat.dvd_refl p)]

theorem background (g : 1<Nat.gcd u v) (t : Nat) (m : t=u ∨ t=v) :
    Period (base u v) t := by
  intro i
  by_cases h : u=2
  · have := twoLeft g h
    have : 2 ∣ t := by omega
    simp [base,h,show (i+t)%2=i%2 by omega]
  by_cases k : v=2
  · have := twoRight g k
    have : 2 ∣ t := by omega
    simp [base,h,k,show (i+t)%2=i%2 by omega]
  simp [base,h,k]

theorem left (g : 1<Nat.gcd u v) (hu : 2≤u) :
    Primitive (low u v) u := by
  constructor
  · intro i;unfold low
    rw [background g u (.inl rfl),marked,show i+u+2=i+2+u by omega,marked]
  intro t e
  have d := e 0
  rw [Nat.zero_add] at d
  unfold low at d
  by_cases h : u=2
  · rw [h];simp [base,h,mark] at d
    omega
  have a : mark u 0=1 := (one _ _).mpr ⟨by omega,Nat.dvd_zero u⟩
  have z : mark u 2=0 := by
    have w : ¬u ∣ 2 := fun l => by
      have := Nat.le_of_dvd (by decide : 0<2) l;omega
    simp [mark,w]
  have j : base u v 0=1 := by
    unfold base;rw [ite_eq_right h];split <;> omega
  rw [Nat.zero_add] at d
  have := small u t
  have := smallBase u v t
  exact ((one u t).mp (by omega)).2

theorem right (g : 1<Nat.gcd u v) (hv : 2≤v) :
    Primitive (high u v) v := by
  constructor
  · intro i;unfold high
    rw [background g v (.inr rfl),show i+v+3=i+3+v by omega,marked,
        show i+v+1=i+1+v by omega,marked]
  intro t e
  by_cases h : v=2
  · have d := e 0
    rw [Nat.zero_add] at d
    unfold high at d
    rw [h]
    by_cases k : u=2 <;> simp [base,h,k,mark] at d <;> omega
  let i := v-3
  have eq : i+3=v := by unfold i;omega
  have a : mark v (i+3)=1 := (one _ _).mpr ⟨by omega,by rw [eq];exact Nat.dvd_refl _⟩
  have z : mark v (i+1)=0 := by
    have w : ¬v ∣ i+1 := fun l => by
      have := Nat.le_of_dvd (by omega : 0<i+1) l;omega
    simp [mark,w]
  have j : base u v i=1 := by
    by_cases k : u=2
    · have := twoLeft g k
      simp [base,k,show i%2=1 by omega]
    simp [base,k,h]
  have d := e i
  unfold high at d
  have := small v (i+t+3)
  have := smallBase u v (i+t)
  have l := ((one v (i+t+3)).mp (by omega)).2
  rw [show i+t+3=v+t by omega] at l
  exact (Nat.dvd_add_iff_right (Nat.dvd_refl v)).mpr l

end Build
open Build

theorem characterize (hb : 3≤b) (hu : 2≤u) (hv : 2≤v) :
    Realizable b u v ↔ 1<Nat.gcd u v := by
  constructor
  · rintro ⟨_,_,dx,dy,x,y,h⟩
    exact sharedFactor hb (by omega) (by omega) x.1 y.1 dx dy (x.varied hu) (y.varied hv) h
  intro g
  refine ⟨low u v,high u v,?_,?_,left g hu,right g hv,make g hb⟩
  · intro i;unfold low
    have := smallBase u v i
    have := small u i
    omega
  intro i;unfold high
  have := smallBase u v i
  have := small v (i+3)
  omega

#print axioms characterize
end Ribbon
