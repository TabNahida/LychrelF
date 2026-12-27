import HalfPlan

/-! Each component gets an interval of consecutive integers. Intervals
    are disjoint along strict edges. Inside a component, recurse on the next
    pair of opposite bits. -/
namespace Half.Time
open Coded
set_option maxHeartbeats 3800000
variable {B : Board} {P : Plans} {n k u v : Nat} {a b : Gate} {x y : Rim}

def place (B : Board) (P : Plans) (n k u s : Nat) (d : Nat) :=
  let i := (P k).slot ((B k).hop u s).rank
  peak (size P n) i.before + min (cost (size P n) i.key - 1) d

noncomputable def point (B : Board) (P : Plans) : Nat → Nat → Nat → Rim → Nat
  | 0, k, u, x => (P k).mark u x.s (kind x.x)
  | n+1, k, u, x =>
    let i := (B k).hop u x.s
    place B P n k u x.s (point B P n i.child i.node (rim x.x))

theorem bounds {i d : Nat} (h : covers ((P k).slot ((B k).hop u i).rank) (P k).tops) :
    peak (size P n) ((P k).slot ((B k).hop u i).rank).before ≤ place B P n k u i d ∧
    place B P n k u i d < peak (size P n) ((P k).slot ((B k).hop u i).rank).before +
      cost (size P n) ((P k).slot ((B k).hop u i).rank).key ∧
    place B P n k u i d < size P (n+1) k := by
  have f := covered (size P n) h
  have c (t : Nat) : 0 < cost (size P n) t := by
    cases t with
    | zero => exact Nat.zero_lt_succ _
    | succ t => exact positive _ _ t
  have j := c ((P k).slot ((B k).hop u i).rank).key
  unfold place
  dsimp only
  rw [size]
  omega

theorem increasing (ok : ∀ i, legal B P i) (len : x.x.length=y.x.length)
    (depth : x.x.length/2=n) (edge : Arc.mk u v x.s a b ∈ (B k).rows)
    (win : Window a b x.x y.word) :
    point B P n k u x < size P n k ∧ point B P n k v y < size P n k ∧
    (point B P n k u x < point B P n k v y ∨
      (u=v ∧ mirrorSum x.word=mirrorSum y.word)) := by
  induction n generalizing k u v a b x y with
  | zero =>
    have e := (ok k _ edge).1 _ (smallKind _) _ (atCenter len (by omega) win)
    change (P k).mark u x.s (kind x.x)<(P k).base ∧
      (P k).mark v y.s (kind y.x)<(P k).base ∧
      ((P k).mark u x.s (kind x.x)<(P k).mark v y.s (kind y.x) ∨
      (u=v ∧ x.s=y.s ∧ kind x.x=kind y.x)) at e
    rw [point,point,size]
    refine ⟨by omega,by omega,?_⟩
    rcases e.2.2 with h|⟨h,g,t⟩
    · exact Or.inl h
    exact Or.inr ⟨h,Rim.eqSum len g (congrArg mirrorSum (kindInj len (by omega) t))⟩
  | succ n ih =>
    have l : x.x=(rim x.x).word := rimEq (by omega)
    have m : y.x=(rim y.x).word := rimEq (by omega)
    rw [l] at win
    obtain ⟨p,q,j,f⟩ := exposed win
    rw [m] at j
    have w := (ok k _ edge).2 _ (rim x.x).tri _ f
    dsimp only [nextOK] at w
    let r := (B k).hop u x.s
    let t := (B k).hop v y.s
    let d := point B P n r.child r.node (rim x.x)
    let e := point B P n t.child t.node (rim y.x)
    have L := bounds (n:=n) (d:=d) w.1
    have R := bounds (n:=n) (d:=e) w.2.1
    rw [point,point]
    refine ⟨L.2.2,R.2.2,?_⟩
    rcases w.2.2 with h|⟨rank,child,key,g,o,c⟩
    · exact Or.inl (Nat.lt_of_lt_of_le L.2.1 (Nat.le_trans (covered (size P n) h) R.1))
    have a := congrArg List.length l
    have b := congrArg List.length m
    rw [Rim.word,frameLen] at a b
    obtain ⟨dl,el,s⟩ := ih (k:=r.child) (x:=rim x.x) (y:=rim y.x)
      (by omega) (by omega) c j
    rcases s with h|⟨h,z⟩
    · apply Or.inl
      dsimp only [place]
      rw [←rank,←child,key,cost]
      unfold r at dl el h
      omega
    · change (B k).backName r.rank r.node=(u,x.s) at g
      change (B k).backName t.rank t.node=(v,y.s) at o
      change r.rank=t.rank at rank
      change r.node=t.node at h
      rw [rank,h,o] at g
      obtain ⟨i,j⟩ := Prod.mk.inj g.symm
      exact Or.inr ⟨i,Rim.eqSum len j (by rw [l,m];exact z)⟩

noncomputable def label (B : Board) (P : Plans) (n : Nat) (z : Bits) :=
  point B P n 0 0 (rim z)

theorem monotone (start : initial B) (ok : ∀ i, legal B P i) {X Y : Bits}
    (len : X.length=Y.length) (depth : (X.length-2)/2=n)
    (win : Window root root X (pad Y)) :
    label B P n X < size P n 0 ∧ label B P n Y < size P n 0 ∧
    (label B P n X < label B P n Y ∨ mirrorSum X=mirrorSum Y) := by
  have big : 2≤X.length := by
    obtain ⟨z,f,g⟩ := win
    exact Nat.le_trans (by decide : 2≤3) (Step.wide f g)
  have l := rimEq big
  have m : Y=(rim Y).word := rimEq (by omega)
  have c := congrArg List.length l
  have d := congrArg List.length m
  rw [Rim.word,frameLen] at c d
  rw [l] at win
  obtain ⟨a,b,h,g⟩ := exposed (x:=rim X) (y:=⟨1,Y,0⟩) win
  change Window a b (rim X).x Y at h
  rw [m] at h
  obtain ⟨p,q,e⟩ := increasing (n:=n) (x:=rim X) (y:=rim Y) ok (by omega)
    (by omega) (start _ (rim X).tri _ g rfl) h
  exact ⟨p,q,e.imp id (fun z => by rw [l,m];exact z.2)⟩

#print axioms monotone
end Half.Time
