import SlowCertificate

/-! Every sampled suffix satisfies the same test, with its own width. -/
namespace Slow
open Shift Middle Coded
open RunShell (Slice)
set_option maxHeartbeats 2100000
variable {b r x y k j h : Nat} {hb : 1<b}

def Test (hb : 1<b) (r h x : Nat) :=
  4≤width hb x ∧ 0<h ∧ Match b (width hb x-2) h x (atTime b x (2*h*(r+1)))

abbrev sample (b r x j : Nat) := atTime b x (j*(r+1))

theorem Test.strict (a : Test hb r h x) (pow : 2^r=b) : Lychrel hb x :=
  (certificate hb pow a.1 a.2.1 a.2.2).1

theorem Test.repeat (a : Test hb r h x) (pow : 2^r=b) (p : 0<j) :
    Test hb r (j*h) x := by
  refine ⟨a.1,Nat.mul_pos p a.2.1,?_⟩
  rw [show 2*(j*h)*(r+1)=j*(2*h*(r+1)) by grind]
  exact (certificate hb pow a.1 a.2.1 a.2.2).2 _

theorem portion (hb : 1<b) (pow : 2^r=b) (w : 4≤width hb x)
    (len : width hb (sample b r x k)=width hb x+k)
    (lo : low hb (sample b r x k) 0=0) (hi : low hb (sample b r x k) 1=0)
    (lt : j<k) : width hb (sample b r x j)=width hb x+j ∧ At hb (sample b r x j) 0 := by
  have p := positive hb (n:=x) (by omega)
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨e,t,_,_⟩ := split hb pow p len lo
    unfold sample at lo hi
    rw [Nat.succ_mul,sum] at lo hi
    have z : Round hb (atTime b x (k*(r+1))) r := ⟨t,lo,hi⟩
    have q := (z.codes pow (by omega)).1
    by_cases eq : j=k
    · subst j;exact ⟨e,q⟩
    exact ih e q.2.1 q.2.2.2 (by omega)

theorem Test.phase (a : Test hb r h x) (pow : 2^r=b) (j : Nat) :
    width hb (sample b r x j)=width hb x+j ∧ At hb (sample b r x j) 0 := by
  have w := a.1
  have m := (a.repeat pow (Nat.zero_lt_succ j)).2.2
  have e : width hb x=width hb x-2+2 := by omega
  have l := m.size hb e
  have q := Nat.le_mul_of_pos_right (Nat.succ j) a.2.1
  have t := m.zeros hb e (by omega) (by omega)
  have p := positive hb (n:=x) (by omega)
  exact portion hb pow w l t.1 (t.2 (firstZero hb pow p (by omega) l t.1)) (by omega)

theorem Test.stay (a : Test hb r h x) (pow : 2^r=b) (j : Nat) :
    Test hb r h (sample b r x j) := by
  obtain ⟨l,q⟩ := a.phase pow j
  have w := a.1
  have fit : 4≤width hb (sample b r x j) := by omega
  obtain ⟨u,v,s⟩ := run hb pow w a.2.1 a.2.2
  obtain ⟨z,rp⟩ := present q fit
  have m := (walk hb pow w l q.2.1 q.2.2.2 v rp h).hit
  have c := (s 0).hit
  rw [v.eq,Nat.zero_add] at c
  refine ⟨fit,a.2.1,?_⟩
  unfold sample
  rw [← sum,Nat.add_comm (j*(r+1)) (2*h*(r+1)),sum,c,m]
  exact rp.formula hb _

#print axioms Test.stay
end Slow
