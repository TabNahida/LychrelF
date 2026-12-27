import FifthSwitch

/-! The varying pattern through outer sums 2, 3 and 1 cannot persist. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

variable {R S T U V A B C : Frame}

theorem Edge.live (w : Edge b r X Y) (band : Band b r)
    (a : Edge b r R X) (d : Edge b r Y Z) (xs : X.s=2) :
    X.q≤2 ∨ 5≤X.q := by
  have hy := w.stop.1.1
  have cy := w.stop.2.2.2
  by_cases y1 : Y.s=1
  · have := w.beforeOne band a y1;omega
  by_cases y2 : Y.s=2
  · exact .inl (w.toTwo band a d y2).1
  have := (w.toThree band a d (by omega)).2.1
  omega

theorem Edge.enter (w : Edge b r X Y) (band : Band b r)
    (a : Edge b r R X) (d : Edge b r Y Z) (ys : Y.s=2) (hi : 5≤Y.q) :
    0<X.u ∧ X.u≤29 ∧ Y.u+2≤b+Y.q := by
  obtain ⟨_,_,_,_,⟨_,_,_,P,_⟩,pace,f,g,_⟩ := w.toTwo band a d ys
  obtain ⟨lo,up,cap⟩ := g hi
  have := P.lowIn band pace f lo up
  have := P.cap
  omega

theorem Edge.fall (w : Edge b r X Y) (band : Band b r)
    (a : Edge b r V X) (d : Edge b r Y Z) (av : Edge b r U V) (ys : Y.s=3) :
    Z.s=1 ∧ ((Z.q=0 ∧ b≤Z.u+1 ∧ Z.u+6≤2*b) ∨ (Z.q=1 ∧ Z.u=0)) := by
  obtain ⟨xs,cap,p,surge,_,_,_,P,_⟩ := w.toThree band a d ys
  have init := (a.enter band av w xs (by omega)).2.2
  have after := P.surge band surge (by omega) (by omega)
  obtain ⟨t,e,shape,_,_,_,Q,_⟩ := d.shape band
  rcases shape with ⟨h,terms,_,dr⟩|⟨pace,_⟩
  · have eq : t=r+1 := by omega
    subst t
    exact ⟨h,Q.drop band dr after⟩
  · unfold Pace at pace;omega

theorem Edge.leave (w : Edge b r X Y) (band : Band b r)
    (a : Edge b r R X) (d : Edge b r Y Z) (e : Edge b r Z W)
    (xs : X.s=1) (init : (X.q=0 ∧ b≤X.u+1 ∧ X.u+6≤2*b) ∨ (X.q=1 ∧ X.u=0)) :
    Y.s=2 ∧ Y.q=2 ∧ b≤Y.u+1 := by
  have ys := w.afterOne band a d xs
  have hb := band.size
  have total := band.exactB
  have iq : Y.q≤2 := by
    rcases d.live band w e ys with h|h
    · exact h
    · have := w.enter band a d ys h;omega
  obtain ⟨_,pos,t,p,⟨q,_,_,P,_⟩,pace,f,_,one,two⟩ := w.toTwo band a d ys
  have te : t=r+3 := by unfold Pace at pace;omega
  subst t
  obtain ⟨first,_,words⟩ := two iq
  have xu : b≤X.u+1 ∧ X.u+6≤2*b := by have := first xs;omega
  obtain ⟨u,L,G,E,H⟩ := P
  rw [f] at L
  rcases words with ⟨hi,j⟩|⟨lo,_⟩
  · have val := penultimate L hi xu (by rw [Nat.pow_add]; omega)
    have j1 := G.bits
    have endval := G
    unfold Gate Out at endval
    have big : p.i=1 := by omega
    have jj : q.j=1 := by omega
    rw [jj,Nat.mul_one] at E
    omega
  · rw [lo] at L
    have := zeroWord L
    have size := G.1
    have bound := Nat.mul_le_mul_right (2^(r+3)) (show 2≤X.u by omega)
    rw [Nat.pow_add] at this bound
    omega

theorem noSurge (band : Band b r)
    (av : Edge b r U V) (a : Edge b r V X) (w : Edge b r X Y) (d : Edge b r Y Z)
    (e : Edge b r Z W) (f : Edge b r W S) (g : Edge b r S T) (h : Edge b r T A) :
    Y.s≠3 := by
  intro ys
  obtain ⟨zs,init⟩ := w.fall band a d av ys
  obtain ⟨ws,wq,wu⟩ := e.leave band d f g zs init
  have hy := f.stop.1.1
  have cap := f.stop.2.2.2
  have ss : S.s=2 := by
    by_cases s1 : S.s=1
    · have := f.beforeOne band e s1;omega
    by_cases s3 : S.s=3
    · have := (f.toThree band e g s3).2.1;omega
    omega
  rcases g.live band f h ss with small|large
  · obtain ⟨_,_,_,_,_,_,_,_,_,two⟩ := f.toTwo band e g ss
    have := (two small).2.1 ws
    omega
  · have := f.enter band e g ss large
    have hb := band.size
    omega

def Standard (X : Frame) := X.s=2 ∧ X.q=1

theorem middle (band : Band b r)
    (a : Edge b r R U) (b' : Edge b r U V) (c : Edge b r V X)
    (d : Edge b r X Y) (e : Edge b r Y Z) (f : Edge b r Z W)
    (g : Edge b r W S) (h : Edge b r S T) (i : Edge b r T A)
    (j : Edge b r A B) (k : Edge b r B C) : Standard Y := by
  have x := noSurge band a b' c d e f g h
  have y := noSurge band b' c d e f g h i
  have z := noSurge band c d e f g h i j
  have ys : Y.s=2 := by
    have v := d.stop.1.1
    have cap := d.stop.2.2.2
    have := d.beforeOne band c
    omega
  have zs : Z.s=2 := by
    have v := e.stop.1.1
    have cap := e.stop.2.2.2
    have := e.beforeOne band d
    omega
  have three := noSurge band d e f g h i j k
  have ws : W.s=2 := by
    have v := f.stop.1.1
    have cap := f.stop.2.2.2
    have := f.beforeOne band e
    omega
  have zq := (f.toTwo band e g ws).1
  obtain ⟨_,_,_,_,_,_,_,_,_,two⟩ := e.toTwo band d f zs
  exact ⟨ys,(two zq).2.1 ys⟩

end MersenneRate
