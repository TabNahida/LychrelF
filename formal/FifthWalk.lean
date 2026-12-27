import FifthCount

/-! Count the partial intervals as well as the completed ones. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

/-- A partial stretch before its closing length increase. -/
inductive Segment (b : Nat) (X Y : Frame) (t : Nat) : Prop
  | make (A H D I J K M N P : Nat) (strip : Strip b X.toRim Y.toRim t)
      (first : X.w+1<2*b) (last : Y.w+1<2*b)
      (outer : Y.s=X.s*2^t+A)
      (second : Lane b X.q Y.q t A 0 H D)
      (third : Lane b X.u Y.u t H D I J)
      (fourth : Lane b X.v Y.v t I J K M)
      (fifth : Lane b X.w Y.w t K M N P)

inductive Same (b : Nat) (X Y : Frame) : Prop
  | make (k j l i m h n o p : Nat) (start : Valid b X.toRim) (stop : Valid b Y.toRim)
      (first : X.w+1<2*b) (last : Y.w+1<2*b)
      (flat : Flat b X.toEnds Y.toEnds) (outer : Y.s=2*X.s+k)
      (second : Cell b X.q Y.q k 0 j l)
      (third : Cell b X.u Y.u j l i m)
      (fourth : Cell b X.v Y.v i m h n)
      (fifth : Cell b X.w Y.w h n o p)

/-- Each pair records the outgoing high digit to use on the next row. -/
inductive Longer (b : Nat) (X Y : Frame) : Prop
  | make (k j l i m h n o p f a c d e u : Nat)
      (start : Valid b X.toRim) (stop : Valid b Y.toRim) (last : Y.w+1<2*b)
      (rise : Rise b X.toEnds Y.toEnds)
      (lo : Out b X.s f)
      (second : Gate b X.q k f j l)
      (third : Gate b X.u j l i m)
      (fourth : Gate b X.v i m h n)
      (fifth : Gate b X.w h n o p)
      (s : Y.s+b*f=1+X.s) (top : X.s+k=b+a)
      (q : Y.q+b*l=a+X.q+f) (cq : X.q+j=c+b*k)
      (du : Y.u+b*m=c+X.u+l) (cu : X.u+i=d+b*j)
      (dv : Y.v+b*n=d+X.v+m) (cv : X.v+h=e+b*i)
      (dw : Y.w+b*p=e+X.w+n) (cw : X.w+o=u+b*h)

theorem Segment.empty (v : Valid b X.toRim) (w : X.w+1<2*b) : Segment b X X 0 :=
  .make 0 0 0 0 0 0 0 0 0 (.empty v) w w (by simp)
    (.nil _) (.nil _) (.nil _) (.nil _)

theorem Segment.snoc (w : Segment b X Y t) (e : Same b Y Z) :
    Segment b X Z (t+1) := by
  cases w with
  | make A H D I J K M N P strip v _ s q u d f =>
    cases e with
    | make k j l i m h n o p start stop _ last flat outer a g b' w' =>
      have st := Stable.make k j l i m h n start stop flat outer a g b'
      refine .make (2*A+k) _ _ _ _ _ _ _ _ (strip.snoc st) v last ?_
        (q.snoc a) (u.snoc g) (d.snoc b') (f.snoc w')
      rw [Nat.pow_succ]
      grind

theorem Segment.close (w : Segment b X Y t) (e : Longer b Y Z) :
    Stretch b X Z t := by
  cases w with
  | make A H D I J K M N P strip v _ s q u d g =>
    cases e with
    | make k j l i m h n o p f a c e r z start stop _ rise lo G B C E S T q' cq u' cu d' cd g' cg =>
      have inc : Increase b Y.toRim Z.toRim :=
        .make k j l i m h n f start stop rise lo G B C (by omega) (by omega)
          (by omega) S (by omega)
      refine ⟨⟨Y.toRim,strip,inc⟩,v,⟨A,0,k,f,a⟩,?_,rfl,?_,?_,?_⟩
      · exact ⟨⟨H,D,j,l,c⟩,⟨I,J,i,m,e⟩,⟨K,M,h,n,r⟩,⟨N,P,o,p,z⟩,
          ⟨Y.q,q,G,q',cq.symm⟩,⟨Y.u,u,B,u',cu.symm⟩,
          ⟨Y.v,d,C,d',cd.symm⟩,⟨Y.w,g,E,g',cg.symm⟩⟩
      · change 1+X.s*2^t+A=Z.s+b*f
        omega
      · change X.s*2^t+A+k=b+a
        omega
      · exact s ▸ lo

def Walk (b : Nat) (Z : Frame) (n g : Nat) :=
  ∃ X t m, Chain b X t g ∧ Segment b X Z m ∧ n=t+m

theorem Walk.empty (v : Valid b X.toRim) (u : X.w+1<2*b) : Walk b X 0 0 :=
  ⟨_,_,_,.nil X,.empty v u,rfl⟩

theorem Walk.same (w : Walk b X t g) (e : Same b X Y) : Walk b Y (t+1) g := by
  obtain ⟨x,m,n,a,s,eq⟩ := w
  exact ⟨x,m,n+1,a,s.snoc e,by omega⟩

theorem Walk.more (w : Walk b X t g) (e : Longer b X Y) :
    Walk b Y (t+1) (g+1) := by
  obtain ⟨x,m,n,a,s,eq⟩ := w
  have v : Valid b Y.toRim := by cases e;assumption
  have u : Y.w+1<2*b := by cases e;assumption
  exact ⟨Y,m+n+1,0,.add a (s.close e),.empty v u,by omega⟩

theorem Walk.finite (w : Walk b Z n g) (band : Band b r) :
    22*n ≤ (22*r+65)*g+(22*r+87) := by
  obtain ⟨x,t,m,a,s,eq⟩ := w
  obtain ⟨k,st,ts⟩ := a.bound band
  have cap := st.short band
  have strip : Strip b x.toRim Z.toRim m := by cases s;assumption
  have last := limit strip band
  rw [Nat.add_mul] at ts ⊢
  omega
end MersenneRate
