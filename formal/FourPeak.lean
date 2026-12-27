import FourSharp

/-! Closing the five-gap lower example and the three-pair cycle. -/
namespace FourPair.Sharp
open EndpointGrowth DyadicGap
set_option maxHeartbeats 2000000
variable {b r t p m n : Nat} {X Y : Rim}

theorem stableNext (hb : 1<b) (x : Board b) (lim : x.rim.s+1<b) :
    ∃ y : Board b, Stable b x.rim y.rim := by
  obtain ⟨y,_,⟨_,s⟩|⟨_,e⟩⟩ := x.step hb
  · exact ⟨_,s⟩
  · have := e.rise.1
    unfold Jump at this
    omega

theorem up (edge : Stable b X Y) (q : X.q+1=b) (hi : b≤X.u) :
    Y.s=2*X.s+1 ∧ Y.q+1=b ∧ 2*X.u≤Y.u+2*b ∧ Y.u+2*b≤2*X.u+1 := by
  cases edge with
  | make k j l i m h n _ _ _ outer second third =>
    have bits := second.1
    have more := third.1
    unfold Gate Out at bits more
    have ks : k=1 := by omega
    have js : j=1 := by omega
    have ls : l=0 := by omega
    have ms : m=1 := by omega
    subst k j l m
    simp only [Cell,Nat.mul_one,Nat.mul_zero] at second third
    omega

theorem down (edge : Stable b X Y) (q : X.q+1=b) (lo : X.u+1<b) :
    Y.s=2*X.s := by
  cases edge with
  | make k j l i m h n _ _ _ outer second third =>
    have bits := second.1
    have more := third.1
    unfold Gate Out at bits more
    omega

theorem finish {z : Ends} (band : Region b (t+3)) (start : z.s=14)
    (q : Board b) (w : Strip b X q.rim (m+3)) (rem : Run b z q.rim.toEnds m)
    (fuel : m+n=t+3) :
    ∃ Y, Block b X Y (t+6) ∧ 2≤Y.s := by
  have hb := band.size
  have total := band.exactB
  have bounds := rem.gap.range
  rw [start] at bounds
  induction n generalizing q m with
  | zero =>
    rw [show m=t+3 by omega] at bounds
    obtain ⟨y,_,⟨_,s⟩|⟨_,e⟩⟩ := q.step (by omega)
    · cases s with
      | make _ _ _ _ _ _ _ _ _ flat =>
        have := flat.1
        unfold Quiet at this
        omega
    · have := e.rise.1
      unfold Jump at this
      rw [show m+3=t+6 by omega] at w
      exact ⟨_,⟨_,w,e⟩,by omega⟩
  | succ n ih =>
    have mag := Nat.pow_le_pow_right (by decide : 0<2) (show m≤t+2 by omega)
    rw [Nat.pow_succ _ (t+2)] at total
    have scale : 4≤2^(t+2) := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤t+2 by omega)
    obtain ⟨y,s⟩ := stableNext (by omega) q (by omega)
    have nr : Run b z y.rim.toEnds (m+1) := by
      cases s with
      | make _ _ _ _ _ _ _ _ _ flat => exact Run.snoc rem flat
    have strip : Strip b X y.rim (m+1+3) := w.snoc s
    have bound := nr.gap.range
    rw [start] at bound
    exact ih y strip nr (by omega) bound

theorem lastGap (pow : p=2^t) (scale : b+3=64*p) :
    ∃ Y, Block b (tail b p) Y (t+6) ∧ 2≤Y.s := by
  have pos : 1≤p := by rw [pow];exact Nat.two_pow_pos _
  have band : Region b (t+3) := ⟨by omega,by rw [Nat.pow_add,←pow];omega⟩
  have hb : 1<b := by omega
  let s : Shell b := ⟨⟨56*p-10,by omega⟩,⟨40*p-13,by omega⟩,[],⟨40*p-14,by omega⟩,
    ⟨56*p-10,by omega⟩⟩
  let x : Board b := ⟨⟨1,hb⟩,⟨b-1,by omega⟩,s,⟨0,by omega⟩,⟨0,by omega⟩,Nat.zero_lt_succ _⟩
  have first : x.rim=tail b p := by
    simp only [x,s,Board.rim,Board.panel,Panel.ends,Shell.s,Shell.q,tail,pt]
    congr 1 <;> omega
  have sx : x.rim.s=1 := by rw [first];rfl
  have qx : x.rim.q+1=b := by rw [first];unfold tail pt;dsimp;omega
  have ux : x.rim.u=112*p-20 := by rw [first];rfl
  obtain ⟨a,e1⟩ := stableNext hb x (by omega)
  have a1 := up e1 qx (by omega)
  obtain ⟨c,e2⟩ := stableNext hb a (by omega)
  have a2 := up e2 a1.2.1 (by omega)
  obtain ⟨d,e3⟩ := stableNext hb c (by omega)
  have a3 := down e3 a2.2.1 (by omega)
  have seq := (((Strip.empty x.valid).snoc e1).snoc e2).snoc e3
  rw [first] at seq
  exact finish (m:=0) (n:=t+3) band (by omega) d seq (.done _) (by omega)

/-- A length r+3 cycle in the three-pair projection: the fourth
sum can be forgotten, with the interior carries chosen freely. -/
theorem three (band : Region b r) :
    ∃ X Y, Link b r X Y ∧ X.u=Y.u ∧ X.v≠Y.v := by
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le band.rank
  have shape := band.exactB
  have bound : b+3=64*2^t := by rw [e,Nat.pow_add] at shape;omega
  have := band.size
  rw [show r=t+3 by omega]
  exact ⟨a b 1,c b 1,⟨gap1 rfl bound,by simp [a,pt];omega,
      by simp [c,pt];omega⟩,rfl,by simp [a,c,pt];omega⟩

theorem five (band : Region b r) : ∃ Y, Streak b r Y 5 := by
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le band.rank
  have shape := band.exactB
  have bound : b+3=64*2^t := by rw [eq,Nat.pow_add] at shape;omega
  obtain ⟨y,w,s⟩ := lastGap rfl bound
  have aa : Best b r (a b 1) (c b 1) :=
    ⟨_,gap1 rfl bound,by simp [credit,a,c,pt];omega⟩
  have cc : Best b r (c b 1) (d b 1) :=
    ⟨_,gap2 rfl bound,by simp [credit,c,d,pt];omega⟩
  have dd : Best b r (d b 1) (mid b) :=
    ⟨_,gap3 rfl bound,by simp [credit,d,mid,pt];omega⟩
  have ee : Best b r (mid b) (tail b (2^t)) :=
    ⟨_,gap4 rfl bound,by simp [credit,mid,tail,pt];omega⟩
  have endval : Best b r (tail b (2^t)) y :=
    ⟨_,w,by simp [credit,s,tail,pt];omega⟩
  exact ⟨_,.add (.add (.add (.add (.add (.nil _) aa) cc) dd) ee) endval⟩

theorem peak (band : Region b r) (k : Nat) : (∃ y, Streak b r y k) ↔ k≤5 := by
  constructor
  · rintro ⟨y,w⟩
    exact w.short band
  have any {m : Nat} (le : k≤m) (h : ∃ y, Streak b r y m) :
      ∃ y, Streak b r y k := by
    induction le with
    | refl => exact h
    | step _ ih =>
      obtain ⟨y,w⟩ := h
      obtain ⟨x,u,_⟩ := w.pop
      exact ih ⟨x,u⟩
  exact fun le => any le (five band)

#print axioms peak
#print axioms three
end FourPair.Sharp
