import SlowMeeting

/-! Primitive affine returns. A return at one delay transfers equality
    at any other delay in both directions along the sampled trajectory. -/
namespace Slow
open Shift Middle
set_option maxHeartbeats 2400000
variable {b r h k x i j : Nat} {hb : 1<b}

def gap (hb : 1<b) (x : Nat) : Int :=
  ↑((b+1)*b^(width hb x-2)) - (x : Int)

theorem scaling {y : Nat} (w : 4≤width hb x) (a : width hb y=width hb x+2*h) :
    Match b (width hb x-2) h x y ↔ gap hb y = (↑(b^h) : Int) * gap hb x := by
  have e : (b+1)*b^(width hb y-2)=(b+1)*b^(width hb x-2)*b^h*b^h := by
    rw [show width hb y-2=width hb x-2+h+h by omega,Nat.pow_add,Nat.pow_add]
    grind
  unfold gap Match
  dsimp only
  rw [e,Int.mul_sub,←Int.natCast_mul,←Int.natCast_mul,Nat.mul_comm (b^h) ((b+1)*_)]
  omega

theorem Test.scale (a : Test hb r h x) (pow : 2^r=b) (i : Nat) :
    gap hb (sample b r x (i+2*h)) = (↑(b^h) : Int) * gap hb (sample b r x i) := by
  have t := a.stay pow i
  unfold sample
  rw [Nat.add_mul,sum]
  exact (scaling t.1 (t.phase pow (2*h)).1).mp t.2.2

theorem Test.detect (a : Test hb r h x) (pow : 2^r=b) (p : 0<k) :
    Test hb r k x ↔
      gap hb (sample b r x (2*k)) = (↑(b^k) : Int) * gap hb x := by
  rw [←scaling a.1 (a.phase pow _).1]
  exact ⟨fun t => t.2.2,fun t => ⟨a.1,p,t⟩⟩

theorem Test.sub (a : Test hb r h x) (d : Test hb r k x) (pow : 2^r=b) (lt : k<h) :
    Test hb r (h-k) x := by
  apply (a.detect pow (by omega : 0<h-k)).mpr
  have f := d.scale pow (2*(h-k))
  rw [show 2*(h-k)+2*k=2*h by omega,(a.detect pow a.2.1).mp a] at f
  have l : b^h=b^k*b^(h-k) := by rw [←Nat.pow_add,show k+(h-k)=h by omega]
  rw [l,Int.natCast_mul,Int.mul_assoc] at f
  exact Int.eq_of_mul_eq_mul_left (by have := Nat.pow_pos (n:=k) (by omega : 0<b);omega) f.symm

theorem Test.gcd (a : Test hb r h x) (d : Test hb r k x) (pow : 2^r=b) :
    Test hb r (Nat.gcd h k) x := by
  suffices z : ∀ t u v, u+v≤t → Test hb r u x → Test hb r v x → Test hb r (Nat.gcd u v) x from
    z _ _ _ (Nat.le_refl _) a d
  intro t
  induction t with
  | zero =>
    intro u v le z _
    have := z.2.1
    omega
  | succ t ih =>
    intro u v le p q
    have l := p.2.1
    have m := q.2.1
    rcases Nat.lt_trichotomy u v with f|rfl|f
    · rw [←Nat.gcd_sub_self_right (Nat.le_of_lt f)]
      exact ih _ _ (by omega) p (q.sub p pow f)
    · rw [Nat.gcd_self]
      exact p
    · rw [←Nat.gcd_sub_self_left (Nat.le_of_lt f)]
      exact ih _ _ (by omega) (p.sub q pow f) q

theorem Test.primitive (a : Test hb r h x) (pow : 2^r=b) :
    ∃ d, 0<d ∧ (∀ k, Test hb r k x ↔ 0<k ∧ d ∣ k) := by
  have least (j : Nat) (t : Test hb r j x) : ∃ d, Test hb r d x ∧ ∀ k, Test hb r k x → d≤k := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases z : ∃ k, Test hb r k x ∧ k<j
      · obtain ⟨k,q,e⟩ := z
        exact ih k e q
      exact ⟨j,t,fun k e => Nat.le_of_not_lt (fun l => z ⟨k,e,l⟩)⟩
  obtain ⟨d,f,e⟩ := least _ a
  refine ⟨d,f.2.1,fun k => ⟨fun p => ⟨p.2.1,?_⟩,?_⟩⟩
  · have h := Nat.le_antisymm (Nat.gcd_le_left k f.2.1) (e _ (f.gcd p pow))
    rw [←h]
    exact Nat.gcd_dvd_right _ _
  · rintro ⟨p,i,rfl⟩
    rw [Nat.mul_comm]
    exact f.repeat pow (by by_cases z : i=0
                           · rw [z,Nat.mul_zero] at p;omega
                           · omega)

theorem Test.transfer (a : Test hb r h x) (pow : 2^r=b) (i k : Nat) :
    Test hb r k (sample b r x i) ↔ Test hb r k x := by
  refine ⟨fun d => ?_,fun t => t.stay pow i⟩
  have u := a.repeat pow (Nat.zero_lt_succ i)
  let m := (i+1)*h
  have l := Nat.le_mul_of_pos_right (i+1) a.2.1
  change i+1≤m at l
  have d' : Test hb r k (sample b r x (2*m)) := by
    have q := d.stay pow (2*m-i)
    unfold sample at q
    rw [←sum,←Nat.add_mul,show i+(2*m-i)=2*m by omega] at q
    exact q
  apply (a.detect pow d.2.1).mpr
  have y := (d'.detect pow d.2.1).mp d'
  have e : sample b r (sample b r x (2*m)) (2*k)=sample b r x (2*k+2*m) := by
    unfold sample
    rw [←sum,Nat.add_comm,←Nat.add_mul]
  change Test hb r m x at u
  rw [e,u.scale pow,(u.detect pow u.2.1).mp u,←Int.mul_assoc,Int.mul_comm (↑(b^k) : Int),
    Int.mul_assoc] at y
  exact Int.eq_of_mul_eq_mul_left (by have := Nat.pow_pos (n:=m) (by omega : 0<b);omega) y

#print axioms Test.primitive
#print axioms Test.transfer
end Slow
