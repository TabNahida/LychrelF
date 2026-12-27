import FourDigits

/-!
One more pair for bases one below a power of two. Each port records
two words of carries during a quiet run, then the carries on the growth
step and the high digit to be paired with the next low digit.
-/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat}
structure Band (b r : Nat) : Prop where
  rank : 2≤r
  exactB : b+1=8*2^r

theorem Band.size (a : Band b r) : 4≤2^r ∧ 31≤b := by
  have h : 4≤2^r := Nat.pow_le_pow_right (by decide : 0<2) a.rank
  have := a.exactB
  omega

structure Port where
  a : Nat
  f : Nat
  i : Nat
  j : Nat
  z : Nat

structure Frame extends Rim where
  w : Nat

variable {c e p q z : Port} {X Y Z W : Frame}

def Pair (b t x y : Nat) (c e : Port) : Prop :=
  ∃ u, Lane b x u t c.a c.f e.a e.f ∧ Gate b u c.i c.j e.i e.j ∧
    y+b*e.j=c.z+u+c.j ∧ e.z+b*c.i=u+e.i

theorem Pair.bounds (w : Pair b t x y c e) :
    c.a<2^t ∧ c.f<2^t ∧ e.a<2^t ∧ e.f<2^t ∧
    c.i≤1 ∧ c.j≤1 ∧ e.i≤1 ∧ e.j≤1 := by
  obtain ⟨u,L,G,_⟩ := w
  have := L.bounds
  have := G.bits
  omega

theorem Pair.cap (w : Pair b t x y c e) :
    e.z<b ∧ y<b+c.z ∧ c.z≤y := by
  obtain ⟨u,_,G,eq,ez⟩ := w
  have := G.bits
  rcases (show c.i=0 ∨ c.i=1 by omega) with hi|hi <;>
    rcases (show e.j=0 ∨ e.j=1 by omega) with lo|lo <;>
    simp only [hi,lo,Gate,Out,Nat.mul_zero,Nat.mul_one] at G eq ez <;> omega

def Feed (b t : Nat) (X Y : Frame) (c : Port) : Prop :=
  ∃ p q e z, Pair b t X.q Y.q c p ∧ Pair b t X.u Y.u p q ∧
    Pair b t X.v Y.v q e ∧ Pair b t X.w Y.w e z

def Stretch (b : Nat) (X Y : Frame) (t : Nat) : Prop :=
  Block b X.toRim Y.toRim t ∧ X.w+1<2*b ∧
  ∃ c : Port, Feed b t X Y c ∧ c.f=0 ∧
    ((1+X.s*2^t+c.a=Y.s+b*c.j) ∧ (X.s*2^t+c.a+c.i=b+c.z) ∧
     Out b (X.s*2^t+c.a) c.j)

def Tight (b r : Nat) (X Y : Frame) :=
  ∃ t, Stretch b X Y t ∧ t+1+credit X.toRim=r+3+credit Y.toRim

def Small (b : Nat) (X : Frame) : Prop :=
  Valid b X.toRim ∧ X.w+1<2*b ∧ X.q<b+X.s ∧ X.s≤3

structure Edge (b r : Nat) (X Y : Frame) : Prop where
  start : Small b X
  stop : Small b Y
  best : Tight b r X Y

section
variable {U V T : Rim}

theorem limit (a : Strip b U T t) (band : Band b r) :
    t+credit U ≤ r+3 := by
  have total := band.exactB
  have e := a.gap
  have both : 0<U.s ∧ T.s<2*b := by cases a; unfold Valid at *;omega
  unfold credit
  split
  · rename_i two
    have := e.gap.time (k:=1) (m:=r+4) (by rw [Nat.pow_add];omega) two
    omega
  · have := e.gap.time (k:=0) (m:=r+4) (by rw [Nat.pow_add];omega) both.1
    omega

theorem cost (w : Block b U V t) (band : Band b r) :
    t+1+credit U ≤ r+3+credit V := by
  obtain ⟨T,a,j⟩ := w
  have lim := limit a band
  have jump := j.rise.1
  unfold Jump at jump
  have total := band.exactB
  have size := band.size
  have start := a.gap
  by_cases large : 2≤V.s
  · rw [show credit V=1 by simp [credit,large]]
    omega
  have zs : T.s=b := by omega
  have pos : 0<U.s := by cases a;unfold Valid at *;omega
  have low := start.gap.range.1
  unfold credit
  split
  · rename_i two
    have := start.gap.time (k:=1) (m:=r+3) (by rw [Nat.pow_add];omega) two
    omega
  · have := start.gap.time (k:=0) (m:=r+3) (by rw [Nat.pow_add];omega) pos
    omega


end

theorem Tight.reset (w : Tight b r X Y) : Y.q<b+Y.s := by
  obtain ⟨_,a,_⟩ := w
  exact a.1.ends.2.2

theorem Tight.small (w : Tight b r X Y) (band : Band b r) : X.s≤3 := by
  obtain ⟨t,⟨⟨T,a,j⟩,_⟩,eq⟩ := w
  have jump := j.rise.1
  have total := band.exactB
  have size := band.size
  unfold Jump at jump
  apply Nat.le_of_not_lt
  intro large
  have s := Nat.le_trans (Nat.mul_le_mul_right (2^t) large) a.gap.gap.range.1
  have cx : credit X.toRim=1 := by simp [credit,show 2≤X.s by omega]
  rw [cx] at eq
  unfold credit at eq
  split at eq
  · rw [show t=r+2 by omega,Nat.pow_add] at s
    omega
  · rw [show t=r+1 by omega,Nat.pow_add] at s
    omega

theorem Tight.inner (w : Tight b r X Y) (a : Tight b r Y Z)
    (d : Tight b r Z W) (band : Band b r) : Edge b r Y Z := by
  have ys := a.small band
  have zs := d.small band
  have zw : Z.w+1<2*b := by obtain ⟨_,q,_⟩ := d;exact q.2.1
  refine ⟨?_,?_,a⟩
  · obtain ⟨_,s,_⟩ := a
    exact ⟨s.1.ends.1,s.2.1,w.reset,ys⟩
  · obtain ⟨_,s,_⟩ := a
    exact ⟨s.1.ends.2.1,zw,s.1.ends.2.2,zs⟩

end MersenneRate
