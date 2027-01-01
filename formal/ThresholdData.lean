import ThresholdRows

/-! The extreme choices and the marked two leave the high and low carries zero. The last two ones reach cut 11. -/
namespace DecimalThreshold
open DecimalMoment
open PellMiddle (tally)
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

variable {P : W → Prop} {r L m d B S E : Nat}

def Row (n k : Nat) (qs : List Nat) :=
  qs.length=n+2 ∧ DecimalMiddle.ways qs=4*3^k ∧ run qs .a=[.b] ∧ 1∈qs

theorem first (h : Row n k qs) (e : q=0 ∨ q=18) : Row (n+1) k (q::qs) := by
  have a : (tiles q).length=1 ∧ edges q .a=[.a] := by rcases e with rfl|rfl <;> decide +kernel
  simp [Row,run,DecimalMiddle.ways,h.1,h.2.1,h.2.2.1,h.2.2.2,a.1,a.2]

theorem second (h : Row n k qs) : Row (n+1) (k+1) (2::qs) := by
  have a : (tiles 2).length=3 ∧ edges 2 .a=[.a] := by decide +kernel
  simp [Row,run,DecimalMiddle.ways,h.1,h.2.1,h.2.2.1,h.2.2.2,a.1,a.2,Nat.pow_succ]
  omega

theorem walk (p : qs∈tray n k) : Row n k qs := by
  have go {n k : Nat} {rs : List (List Nat)} {w : List Nat} (h : w∈unmarked rs)
      (g : ∀ t∈rs, Row n k t) : Row (n+1) k w := by
    rcases List.mem_append.mp h with r|r
    · obtain ⟨x,d,rfl⟩ := List.mem_map.mp r
      exact first (g _ d) (.inl rfl)
    obtain ⟨x,d,rfl⟩ := List.mem_map.mp r
    exact first (g _ d) (.inr rfl)
  induction n generalizing k qs with
  | zero =>
    cases k with
    | zero =>
      obtain rfl := List.mem_singleton.mp p
      unfold Row
      decide +kernel
    | succ i => simp [tray] at p
  | succ n ih =>
    cases k with
    | zero => exact go p (fun _ m => ih m)
    | succ k =>
      rcases List.mem_append.mp p with r|r
      · exact go r (fun _ m => ih m)
      obtain ⟨x,d,rfl⟩ := List.mem_map.mp r
      exact second (ih d)

theorem mismatch (f : w∈flank qs [v]) (a : 1∈qs) : w≠w.reverse := by
  induction qs generalizing w with
  | nil => contradiction
  | cons q qs ih =>
    obtain ⟨x,y,u,d,rfl,rfl⟩ := member.mp f
    intro e
    have equal : wrap x u y=wrap y u.reverse x := by simpa [wrap] using e
    obtain ⟨z,_,r⟩ := unwrap equal
    rcases List.mem_cons.mp a with l|l
    · rw [z] at l;omega
    exact ih d l r

#print axioms walk
#print axioms mismatch
end DecimalThreshold
