import QuarterTiny
import QuarterShape
import DeficitVisit

namespace DecimalRead.Quarter
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

theorem noOne (hx : 0<x) (r : Repeats G x 0 p) :
    4*W (O x p)≠4*W x+p+1 := by
  intro e
  have d := surplus hx r e (by omega)
  have u : run x p=1 := by have := count hx r; omega
  have h := noClose hx r (by omega) (by omega)
  rw [u] at h
  have v : p=3 ∨ p=7 := by omega
  rcases v with a|a
  · exact h (by rw [a];exact reject3)
  · exact h (by rw [a];exact reject7)

theorem exactlyTwo (hx : 0<x) (r : Repeats G x 0 p)
    (e : 4*W (O x p)=4*W x+p+2) : p=2 ∧
    (∀ t, G (O x t)+G (O x (t+1))=1) ∧
    VanLandingham.Lychrel 10 x ∧ Coded.Lychrel ten (T x) := by
  have d := surplus hx r e (by omega)
  have u : run x p=2 := by have := count hx r;omega
  have h := noClose hx r (by omega) (by omega)
  rw [u] at h
  have v : p=2 ∨ p=6 ∨ p=10 ∨ p=14 ∨ p=18 := by omega
  rcases v with a|a|a|a|a
  · have w : 2*W (O x p) = 2*W x+p := by omega
    exact ⟨a,Deficit.zeroDeficit hx (by omega) r w,Deficit.zeroTail hx (by omega) r w⟩
  · exact (h (by rw [a];exact reject6)).elim
  · exact (h (by rw [a];exact reject10)).elim
  · exact (h (by rw [a];exact reject14)).elim
  · exact (h (by rw [a];exact reject18)).elim

theorem exactlyZero (hx : 0<x) (hp : 0<p) (r : Repeats G x 0 p)
    (e : 4*W (O x p)=4*W x+p) : slow x ∧ Repeats G x 0 4 := by
  have free (i : Nat) : run (O x i) p=0 := by
    rw [rotate hx r]
    have a := count hx r
    omega
  have h (n : Nat) : run x n=0 :=
    allZero (fun j _ => none (free j) 0 hp)
  have s := permanent hx h
  have shiftBy (m n : Nat) : 4*W (O x (m+n*p)) = 4*W (O x m)+n*p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul n p,←Nat.add_assoc m]
      have a := count (at_pos hx (m+n*p)) (after r _)
      rw [free,shift] at a
      omega
  have t : slow x := by
    intro i
    have b := s (i+9*p-9)
    rw [shift,shift,show 9+(i+9*p-9+4)=i+4+9*p by omega,
      show 9+(i+9*p-9)=i+9*p by omega] at b
    have g := shiftBy (i+4) 9
    have k := shiftBy i 9
    omega
  exact ⟨t,(everyFour hx t).1⟩

/-- Between two flat portions of the fee record, a complete period
with small excess has one of the four shapes, with nine final zeros. -/
theorem cycleShape (hx : 0<x) (hp : 9≤p) (r : Repeats G x 0 p)
    (h : run x p<6) (s : 9*run x p<p) :
    ∃ i, run (O x i) 9=0 ∧ whole (track (O x (i+9)) (p-9)) ∧
      run (O x (i+9)) (p-9)=run x p := by
  obtain ⟨i,l,u⟩ := quietTurn hx r s
  have a : run (O (O x i) 9) (p-9)=run x p := by
    have v := plus (O x i) 9 (p-9)
    rw [Nat.add_sub_of_le hp,rotate hx r,l,Nat.zero_add] at v
    exact v.symm
  refine ⟨i,l,?_,by rw [←shift];exact a⟩
  rw [←shift]
  exact shapes (at_pos hx i) l (by rw [shift,shift,Nat.add_sub_of_le hp];exact u)
    (by rw [a];exact h)

end DecimalRead.Quarter
