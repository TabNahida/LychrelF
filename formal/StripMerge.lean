import StripChain

/-! When the first observation does not include a gain, it suffices to
observe two gains anywhere. A merger at a gain has just one possible
nonzero input difference. The preceding observation excludes it. -/
namespace DecimalStrip
set_option maxHeartbeats 700000
variable {s m r t : Gate} {u v w z : Pair} {d n : Nat}

/-- At a gain the two incoming first sums can differ by nine if
the outgoing sums coincide. A preceding step excludes this. -/
def DistinctNine (u w : Pair) : Prop :=
  u.y = w.y → u.y ≠ 9 → u.x ≠ w.x+9 ∧ w.x ≠ u.x+9

theorem prior (bit : d=1 ∨ d=10) (e : Together d u v w z) :
    DistinctNine v z := by
  rcases bit with h|h <;> subst d
  · obtain ⟨s,m,r,t,e,f⟩ := e
    obtain ⟨_,⟨ma,mc⟩,⟨ta,tc⟩,h,l,i,j,E,F,x,y⟩ := e
    obtain ⟨_,⟨ra,rc⟩,_,H,L,I,J,U,V,X,Y⟩ := f
    have ee := law (.inl rfl) E
    have uu := law (.inl rfl) U
    rw [←x] at ee
    rw [←X] at uu
    intro h1 h2
    obtain ⟨c,b⟩ := equal_second ma mc ra rc ta tc F V (by rw [←y,←Y,h1])
    have a0 : m.a=r.a := b.resolve_right (by rw [←y]; exact h2)
    omega
  · obtain ⟨i,j,a⟩ := (gain_output e).1
    intro b _
    omega

theorem merger (e : Together 10 u v w v) :
    u.y=w.y ∧ (u.x=w.x ∨ u.y≠9 ∧ (u.x=w.x+9 ∨ w.x=u.x+9)) := by
  obtain ⟨s,m,r,t,e,f⟩ := e
  have same := (gain_inner e f).1
  obtain ⟨_,⟨ma,mc⟩,_,h,l,i,j,E,F,x,y⟩ := e
  obtain ⟨_,⟨ra,rc⟩,_,H,L,I,J,U,V,X,Y⟩ := f
  have ee := law (.inr rfl) E
  have ff := law (.inr rfl) F
  have uu := law (.inr rfl) U
  have vv := law (.inr rfl) V
  rw [←x] at ee
  rw [←y] at ff
  rw [←X] at uu
  rw [←Y] at vv
  refine ⟨same,?_⟩
  by_cases b : m.c=r.c
  · left; omega
  · right
    refine ⟨?_,by omega⟩
    intro n
    obtain ⟨_,_,j1,_,e1⟩ := F
    obtain ⟨_,_,j2,_,e2⟩ := V
    rw [←same] at e2
    rw [n] at e1 e2
    exact b (nine_carry e1 e2 mc rc j1 j2)

theorem backward {D : Nat → Nat} {X Y : Nat → Pair} {n : Nat}
    (steps : ∀ i, i<n → Track D X Y i)
    (same : X n=Y n) (k : Nat) (lo : 1≤k) (hi : k≤n) : X k=Y k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : k=n+1
    · subst k; exact same
    apply ih (fun i h => steps i (by omega)) _ (by omega)
    obtain ⟨bit,e⟩ := steps n (by omega)
    rcases bit with b|b <;> rw [b] at e
    · exact ordinary_input e same
    · rw [←same] at e
      have p := steps (n-1) (by omega)
      have z := prior p.1 p.2
      rw [show n-1+1=n by omega] at z
      obtain ⟨a,h⟩ := merger e
      apply equal_pair _ a
      rcases h with h|⟨j,h⟩
      · exact h
      · have y := z a j
        omega

theorem two_gains {D : Nat → Nat} {X Y : Nat → Pair} {n i j : Nat}
    (steps : ∀ t, t<n → Track D X Y t)
    (a : i<j) (b : j<n) (x : D i=10) (y : D j=10)
    (k : Nat) (lo : 1≤k) (hi : k≤n) : X k=Y k := by
  have endg : D (i+1+(j-(i+1)))=10 := by rw [show i+1+(j-(i+1))=j by omega,y]
  have mid := between (fun q _ h => steps q (by omega)) x endg
  by_cases small : k≤i+1
  · exact backward (fun q h => steps q (by omega)) mid k lo small
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨bit,s,m,r,t,e,f⟩ := steps k (by omega)
    have prev : X k=Y k := by
      by_cases h : k=i+1
      · rw [h]; exact mid
      · exact ih (by omega) (by omega) (by omega)
    rw [←prev] at f
    exact (deterministic bit e f).2

end DecimalStrip
