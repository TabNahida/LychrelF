import CapTie

/-!
Two inequalities obeyed by the sums immediately after a growth.
They suffice to discard the remaining five-pair candidates.
-/
namespace MersenneRate.Cap
open FourPair
set_option maxHeartbeats 2000000
variable {b t r P C B x y u v z S T a f h d i j k l m n : Nat}
variable {p q : Port} {X Y : Frame}

def Neighbors (b R Z : Nat) :=
  (R≤Z+1 ∧ Z≤R+1) ∨ (R=0 ∧ Z+1=b) ∨ (Z=0 ∧ R+1=b)

def Joined (b z y v : Nat) :=
  ∃ R, R<b ∧ v<b ∧ y=z+R ∧ Neighbors b R v

theorem shifted (w : Pair b t x y p q) : Joined b p.z y q.z := by
  obtain ⟨hz,cap,low⟩ := w.cap
  obtain ⟨u,_,g,ey,ez⟩ := w
  have := g.bits
  refine ⟨y-p.z,by omega,hz,by omega,?_⟩
  unfold Neighbors
  rcases (show p.i=0 ∨ p.i=1 by omega) with hi|hi <;>
    rcases (show q.j=0 ∨ q.j=1 by omega) with lo|lo <;>
      simp only [hi,lo,Nat.mul_zero,Nat.mul_one] at ey ez <;> omega

/-- A small second pair allows no wrap to the top digit. -/
theorem outer (z0 : z≤x ∧ x≤z+1) (first : Joined b z y u) (next : v<b+u)
    (above : x<y) (below : y+1<b) : v+x≤b+y+1 := by
  obtain ⟨R,small,digit,total,near⟩ := first
  unfold Neighbors at near
  omega

/-- At any three consecutive interior pairs, the middle sum being large
but lower than its predecessor by at least two precludes both wraps. -/
theorem inner (prev : z<b) (first : Joined b z x u) (second : Joined b u y v)
    (last : v≤n ∧ n<v+b) (large : b≤y) (drop : y+2≤x) :
    y≤b+n ∧ n+x≤2*b+y := by
  obtain ⟨R,sr,du,ex,e⟩ := first
  obtain ⟨S,ss,dv,ey,h⟩ := second
  unfold Neighbors at e h
  omega

/-- Each accepted five-pair prefix at the cutoff satisfies one disjunct. -/
def Forbidden (b : Nat) (Y : Frame) :=
  (Y.s<Y.q ∧ Y.q+1<b ∧ b+Y.q+1<Y.u+Y.s) ∨
  (b≤Y.v ∧ Y.v+2≤Y.u ∧ (b+Y.w<Y.v ∨ 2*b+Y.v<Y.w+Y.u))

/-- True after every completed gap, regardless of the delay. -/
theorem after_growth (w : Stretch b X Y t) (hb : 31≤b) (small : Y.s≤3) :
    Y.s≤Y.q+1 ∧ ¬ Forbidden b Y := by
  obtain ⟨_,_,c,⟨p,q,e,h,A,B,D,E⟩,_,top,hi,lo⟩ := w
  have := A.bounds
  have one : c.j=1 := by
    rcases lo with ⟨j,_⟩|⟨j,_⟩
    · rw [j,Nat.mul_zero] at top;omega
    · exact j
  rw [one,Nat.mul_one] at top
  have first : c.z≤Y.s ∧ Y.s≤c.z+1 := by omega
  have cap := A.cap
  have last := E.cap
  refine ⟨by omega,?_⟩
  rintro (⟨above,below,bad⟩|⟨large,drop,bad⟩)
  · exact Nat.not_lt_of_ge (outer first (shifted A) B.cap.2.1 above below) bad
  · have := inner cap.1 (shifted B) (shifted D) ⟨last.2.2,by omega⟩ large drop
    omega

end MersenneRate.Cap
