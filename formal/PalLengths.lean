import PalSplit

/-! Length bounds, measured in additions between the first and last
    palindromes of a consecutive string. -/
namespace PalSteps
open Middle Ordinary
set_option maxHeartbeats 2300000
variable {b r v u a x y z j k n : Nat} {hb : 1<b}

/-- Largest exponent of two strictly below the radix. -/
def Band (b r : Nat) := 2^r<b ∧ b≤2^(r+1)

/-- The odd part of b+1 is u, and b is odd. -/
def Part (b v u : Nat) := b+1=2^(v+1)*u ∧ u%2=1

theorem Band.bound (w : Band b r) (p : Alive b x) (s : scaled hb x n) :
    n≤r ∧ (n=r → mono hb x 1) := by
  have l := p.lead hb
  have t := s.fit 0
  have m := Nat.mul_le_mul_left (2^n) (show 1≤low hb x 0 from l)
  rw [Nat.mul_one] at m
  have g := w.2
  constructor
  · by_cases h : r+1≤n
    · have := Nat.pow_le_pow_right (by decide : 0<2) h; omega
    omega
  intro eq i
  have q := s.fit i
  rw [eq] at q
  rw [Nat.pow_succ] at g
  by_cases h : 2≤low hb x i
  · have := Nat.mul_le_mul_left (2^r) h;omega
  omega

theorem Band.enough (w : Band b r) (m : mono hb x 1) : fits hb x r := by
  intro i
  rcases m i with t|t
  · rw [t,Nat.mul_zero];omega
  rw [t,Nat.mul_one]; exact w.1

theorem Part.unique (w : Part b v u) (e : 2^(j+1)*a=b+1) :
    j≤v ∧ (j=v → a=u) ∧ u≤a := by
  rw [w.1] at e
  have h : j≤v := by
    by_cases l : v<j
    · have g : j+1=v+1+((j-v-1)+1) := by omega
      rw [g,Nat.pow_add,Nat.mul_assoc] at e
      have z := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e
      rw [Nat.pow_succ',Nat.mul_assoc] at z
      have := w.2
      omega
    omega
  refine ⟨h,?_,?_⟩
  · intro t;rw [t] at e;exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e
  have g := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤v+1 by omega)
  have p := Nat.mul_le_mul_right a g
  rw [e] at p
  exact Nat.le_of_mul_le_mul_left p (Nat.two_pow_pos _)

theorem Band.after (base : 2<b) (w : Band b r) (part : Part b v u)
    (ne : 1<u) (c : Chain b y k) (e : low hb y 0=1) :
    k≤r ∧ (k=r → mono hb y 1) := by
  rcases subdivision base c hb with s|⟨j,t,_,u,_,_,_⟩
  · exact w.bound c.head s
  have := (part.unique u).2.2;omega

theorem evenBound (hb : 1<b) (w : Band b r) (even : b%2=0) (c : Chain b x n) :
    n≤r ∧ (n=r → mono hb x 1) := by
  have f (j : Nat) (h : j≤n) : scaled hb x j := by
    induction j with
    | zero => intro i;rw [Nat.pow_zero,Nat.one_mul];rfl
    | succ j ih =>
      have a := c.cut (j:=j) (by omega)
      have g : rev b (next b (orbit b x j))=next b (orbit b x j) := c.2 _ h
      have z : upper hb (orbit b x j) 0=0 := by
        have d : upper hb (orbit b x j) 0≤1 := bit_bound hb _ _
        by_cases t : upper hb (orbit b x j) 0=1
        · have l := (grows hb _ a.out.1).2 t
          rw [equalEnds hb g] at l
          have r := PowerRoots.col hb (size hb a.out.1)
          have k : lower hb (orbit b x j) 0=0 := rfl
          rw [a.out.row hb] at r
          unfold PowerRoots.Col at r
          omega
        omega
      have q : Quiet hb (orbit b x j) := by
        intro i e;rw [←still z g i e];exact small hb _ _
      intro i
      change low hb (next b (orbit b x j)) i=_
      rw [quietDigits a.out q,ih (by omega),Nat.pow_succ',Nat.mul_assoc]
  exact w.bound c.head (f _ (Nat.le_refl _))

theorem evenMax (hb : 1<b) (w : Band b r) (even : b%2=0) :
    Chain b x r ↔ Alive b x ∧ mono hb x 1 := by
  exact ⟨fun c => ⟨c.head,(evenBound hb w even c).2 rfl⟩,
    fun ⟨h,m⟩ => (fitSteps h (w.enough m)).1⟩

theorem oddBound (base : 2<b) (hb : 1<b) (w : Band b r) (part : Part b v u) (ne : 1<u)
    (c : Chain b x n) :
    n≤v+1+r ∧ (n=v+1+r → mono hb x u ∧ sparse hb x) := by
  rcases subdivision base c hb with s|⟨j,k,e,f,m,d,y⟩
  · have := (w.bound c.head s).1;omega
  obtain ⟨hj,l,_⟩ := part.unique f
  obtain ⟨hk,h⟩ := w.after base part ne y d.1
  refine ⟨by omega,fun eq => ⟨?_,d.bits.mp (h (by omega))⟩⟩
  rwa [←l (by omega)]

theorem oddMax (base : 2<b) (hb : 1<b) (w : Band b r) (part : Part b v u) (ne : 1<u) :
    Chain b x (v+1+r) ↔ Alive b x ∧ mono hb x u ∧ sparse hb x := by
  refine ⟨fun c => ⟨c.head,(oddBound base hb w part ne c).2 rfl⟩,?_⟩
  rintro ⟨p,m,s⟩
  obtain ⟨c,d⟩ := makeJump p m part.1.symm
  exact c.join (fitSteps c.out (w.enough (d.bits.mpr s))).1

end PalSteps
